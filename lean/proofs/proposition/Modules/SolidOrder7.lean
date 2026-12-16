import SolidMetricCertificate

namespace Solid7x5

private def R := solidArc 7 ![126, 16, 98, 22, 68, 90, 10]

private def distances : Fin 7 → Fin 7 → ℕ :=
  ![![0, 1, 1, 1, 1, 1, 1], ![7, 0, 2, 3, 1, 3, 2], ![7, 1, 0, 2, 2, 1, 1], ![7, 1, 1, 0, 1, 2, 2], ![7, 2, 1, 2, 0, 2, 1], ![7, 1, 2, 1, 1, 0, 1], ![7, 1, 2, 1, 2, 3, 0]]

private def resolving : Finset (Fin 7) := {0, 2, 3, 4, 5}

private def obligations : Fin 5 → Fin 7 × Fin 7 :=
  ![(0, 6), (2, 4), (3, 6), (4, 1), (5, 6)]

private theorem rel : (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u) := by
  unfold R
  decide +kernel

private theorem distance_diagonal : ∀ u, distances u u = 0 := by
  decide +kernel

private theorem distance_bound : ∀ u v, distances u v ≤ 7 := by
  decide +kernel

private theorem distance_step : ∀ w u v, R u v → distances w u < 7 →
      distances w v < 7 ∧ distances w v ≤ distances w u + 1 := by
  unfold R
  decide +kernel

private theorem distance_predecessor : ∀ w v, w ≠ v → distances w v < 7 →
      ∃ u, R u v ∧ distances w u + 1 = distances w v := by
  unfold R
  decide +kernel

private theorem resolving_upper : ∀ u v, u ≠ v → ∃ w ∈ resolving, distances w u < distances w v := by
  decide +kernel

private theorem obligations_distinct : ∀ i, (obligations i).1 ≠ (obligations i).2 := by
  decide +kernel

private theorem obligations_disjoint : ∀ i j, i ≠ j → ∀ w : Fin 7,
    distances w (obligations i).1 < distances w (obligations i).2 →
      ¬ distances w (obligations j).1 < distances w (obligations j).2 := by
  decide +kernel

theorem realized : ∃ R : Fin 7 → Fin 7 → Prop,
    ((∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)) ∧
    sInf {m : ℕ | ∃ S : Finset (Fin 7), solidResolves (solidDist R) (S : Set (Fin 7)) ∧
      S.card = m} = 5 := by
  exact ⟨R, rel, solid_exact_of_certificate R distances
    (solidDist_table (by decide) R distances distance_diagonal distance_step distance_predecessor)
    distance_bound resolving (by decide) resolving_upper obligations obligations_distinct obligations_disjoint⟩

end Solid7x5

namespace Solid7x6

private def R := solidArc 7 ![126, 12, 32, 100, 78, 18, 38]

private def distances : Fin 7 → Fin 7 → ℕ :=
  ![![0, 1, 1, 1, 1, 1, 1], ![7, 0, 1, 1, 3, 2, 2], ![7, 2, 0, 3, 2, 1, 3], ![7, 2, 1, 0, 2, 1, 1], ![7, 1, 1, 1, 0, 2, 1], ![7, 1, 2, 2, 1, 0, 2], ![7, 1, 1, 2, 2, 1, 0]]

private def resolving : Finset (Fin 7) := {0, 1, 3, 4, 5, 6}

private def obligations : Fin 6 → Fin 7 × Fin 7 :=
  ![(0, 6), (2, 6), (3, 2), (4, 5), (5, 2), (6, 3)]

private theorem rel : (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u) := by
  unfold R
  decide +kernel

private theorem distance_diagonal : ∀ u, distances u u = 0 := by
  decide +kernel

private theorem distance_bound : ∀ u v, distances u v ≤ 7 := by
  decide +kernel

private theorem distance_step : ∀ w u v, R u v → distances w u < 7 →
      distances w v < 7 ∧ distances w v ≤ distances w u + 1 := by
  unfold R
  decide +kernel

private theorem distance_predecessor : ∀ w v, w ≠ v → distances w v < 7 →
      ∃ u, R u v ∧ distances w u + 1 = distances w v := by
  unfold R
  decide +kernel

private theorem resolving_upper : ∀ u v, u ≠ v → ∃ w ∈ resolving, distances w u < distances w v := by
  decide +kernel

private theorem obligations_distinct : ∀ i, (obligations i).1 ≠ (obligations i).2 := by
  decide +kernel

private theorem obligations_disjoint : ∀ i j, i ≠ j → ∀ w : Fin 7,
    distances w (obligations i).1 < distances w (obligations i).2 →
      ¬ distances w (obligations j).1 < distances w (obligations j).2 := by
  decide +kernel

theorem realized : ∃ R : Fin 7 → Fin 7 → Prop,
    ((∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)) ∧
    sInf {m : ℕ | ∃ S : Finset (Fin 7), solidResolves (solidDist R) (S : Set (Fin 7)) ∧
      S.card = m} = 6 := by
  exact ⟨R, rel, solid_exact_of_certificate R distances
    (solidDist_table (by decide) R distances distance_diagonal distance_step distance_predecessor)
    distance_bound resolving (by decide) resolving_upper obligations obligations_distinct obligations_disjoint⟩

end Solid7x6

namespace Solid7x7

private def R := solidArc 7 ![126, 68, 56, 98, 106, 66, 4]

private def distances : Fin 7 → Fin 7 → ℕ :=
  ![![0, 1, 1, 1, 1, 1, 1], ![7, 0, 1, 2, 2, 2, 1], ![7, 2, 0, 1, 1, 1, 2], ![7, 1, 2, 0, 3, 1, 1], ![7, 1, 2, 1, 0, 1, 1], ![7, 1, 2, 3, 3, 0, 1], ![7, 3, 1, 2, 2, 2, 0]]

private def resolving : Finset (Fin 7) := {0, 1, 2, 3, 4, 5, 6}

private def obligations : Fin 7 → Fin 7 × Fin 7 :=
  ![(0, 6), (1, 6), (2, 6), (3, 5), (4, 5), (5, 3), (6, 1)]

private theorem rel : (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u) := by
  unfold R
  decide +kernel

private theorem distance_diagonal : ∀ u, distances u u = 0 := by
  decide +kernel

private theorem distance_bound : ∀ u v, distances u v ≤ 7 := by
  decide +kernel

private theorem distance_step : ∀ w u v, R u v → distances w u < 7 →
      distances w v < 7 ∧ distances w v ≤ distances w u + 1 := by
  unfold R
  decide +kernel

private theorem distance_predecessor : ∀ w v, w ≠ v → distances w v < 7 →
      ∃ u, R u v ∧ distances w u + 1 = distances w v := by
  unfold R
  decide +kernel

private theorem resolving_upper : ∀ u v, u ≠ v → ∃ w ∈ resolving, distances w u < distances w v := by
  decide +kernel

private theorem obligations_distinct : ∀ i, (obligations i).1 ≠ (obligations i).2 := by
  decide +kernel

private theorem obligations_disjoint : ∀ i j, i ≠ j → ∀ w : Fin 7,
    distances w (obligations i).1 < distances w (obligations i).2 →
      ¬ distances w (obligations j).1 < distances w (obligations j).2 := by
  decide +kernel

theorem realized : ∃ R : Fin 7 → Fin 7 → Prop,
    ((∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)) ∧
    sInf {m : ℕ | ∃ S : Finset (Fin 7), solidResolves (solidDist R) (S : Set (Fin 7)) ∧
      S.card = m} = 7 := by
  exact ⟨R, rel, solid_exact_of_certificate R distances
    (solidDist_table (by decide) R distances distance_diagonal distance_step distance_predecessor)
    distance_bound resolving (by decide) resolving_upper obligations obligations_distinct obligations_disjoint⟩

end Solid7x7
