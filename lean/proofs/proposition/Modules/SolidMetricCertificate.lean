import SolidMetricCore

def solidArc (n : ℕ) (rows : Fin n → ℕ) (u v : Fin n) : Prop :=
  (rows u).testBit v.val = true

instance (n : ℕ) (rows : Fin n → ℕ) (u v : Fin n) : Decidable (solidArc n rows u v) := by
  unfold solidArc
  infer_instance

def solidLift (n k : ℕ) : ℕ∞ := if k < n then (k : ℕ∞) else ⊤

theorem solidLift_lt (n a b : ℕ) (ha : a ≤ n) (hb : b ≤ n) :
    solidLift n a < solidLift n b ↔ a < b := by
  unfold solidLift
  split <;> split
  · exact ENat.natCast_lt_natCast
  · rename_i ha hb
    have hlt : a < b := by omega
    simp [hlt, ENat.natCast_lt_top]
  · rename_i ha hb
    have hlt : ¬ a < b := by omega
    simp [hlt]
  · rename_i ha hb
    have hlt : ¬ a < b := by omega
    simp [hlt]

theorem solidDist_table {n : ℕ} (hn : 0 < n) (R : Fin n → Fin n → Prop)
    (D : Fin n → Fin n → ℕ) (h0 : ∀ u, D u u = 0)
    (hstep : ∀ w u v, R u v → D w u < n → D w v < n ∧ D w v ≤ D w u + 1)
    (hpred : ∀ w v, w ≠ v → D w v < n → ∃ u, R u v ∧ D w u + 1 = D w v) :
    ∀ w v, solidDist R w v = solidLift n (D w v) := by
  intro w
  apply solidDist_eq_of_labels
  · simp [solidLift,h0,hn]
  · intro u v hr
    by_cases hu : D w u < n
    · obtain ⟨hv,hle⟩ := hstep w u v hr hu
      simp only [solidLift, ite_eq_left hu, ite_eq_left hv]
      exact_mod_cast hle
    · simp [solidLift,hu]
  · intro v k hne hv
    have hfin : D w v < n := by
      by_contra h
      simp [solidLift,h] at hv
    obtain ⟨u,hu,he⟩ := hpred w v hne.symm hfin
    have hu' : D w u < n := by omega
    refine ⟨u,hu,?_⟩
    simp only [solidLift, ite_eq_left hu'] at ⊢
    rw [← hv, solidLift, ite_eq_left hfin]
    exact_mod_cast he

theorem solid_exact_of_certificate {n k : ℕ} (R : Fin n → Fin n → Prop)
    (D : Fin n → Fin n → ℕ)
    (hd : ∀ u v, solidDist R u v = solidLift n (D u v))
    (hbound : ∀ u v, D u v ≤ n)
    (S : Finset (Fin n)) (hcard : S.card = k)
    (hupper : ∀ u v, u ≠ v → ∃ w ∈ S, D w u < D w v)
    (pairs : Fin k → Fin n × Fin n)
    (hp : ∀ i, (pairs i).1 ≠ (pairs i).2)
    (hdisj : ∀ i j : Fin k, i ≠ j → ∀ w : Fin n,
      D w (pairs i).1 < D w (pairs i).2 → ¬ D w (pairs j).1 < D w (pairs j).2) :
    sInf {m : ℕ | ∃ T : Finset (Fin n), solidResolves (solidDist R) (T : Set (Fin n)) ∧
      T.card = m} = k := by
  classical
  have eq_lt (w u v : Fin n) :
      solidDist R w u < solidDist R w v ↔ D w u < D w v := by
    rw [hd,hd, solidLift_lt n _ _ (hbound _ _) (hbound _ _)]
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨S, (solidResolves_iff_ordered _ _).mpr ?_, hcard⟩
    intro u v hne
    obtain ⟨w,hw,hlt⟩ := hupper u v hne
    exact ⟨w,hw,(eq_lt _ _ _).mpr hlt⟩
  · rintro m ⟨T,hT,rfl⟩
    have ord := (solidResolves_iff_ordered _ _).mp hT
    have hw (i : Fin k) :
        ∃ w : T, D w (pairs i).1 < D w (pairs i).2 := by
      obtain ⟨w,hmem,hlt⟩ := ord _ _ (hp i)
      exact ⟨⟨w,hmem⟩,(eq_lt _ _ _).mp hlt⟩
    choose f hf using hw
    have hinj : Function.Injective f := by
      intro i j he
      by_contra hne
      have hj := hf j
      rw [← he] at hj
      exact hdisj i j hne (f i) (hf i) hj
    simpa using Fintype.card_le_of_injective f hinj
