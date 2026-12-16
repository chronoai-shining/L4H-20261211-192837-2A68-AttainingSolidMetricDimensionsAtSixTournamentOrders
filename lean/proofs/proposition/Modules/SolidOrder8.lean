import SolidMetricCertificate

namespace Solid8x5

private def R := solidArc 8 ![130, 24, 107, 177, 101, 67, 139, 54]

private def distances : Fin 8 → Fin 8 → ℕ :=
  ![![0, 1, 2, 2, 2, 2, 3, 1], ![2, 0, 2, 1, 1, 2, 2, 2], ![1, 1, 0, 1, 2, 1, 1, 2], ![1, 2, 2, 0, 1, 1, 2, 1], ![1, 2, 1, 2, 0, 1, 1, 2], ![1, 1, 3, 2, 2, 0, 1, 2], ![1, 1, 2, 1, 2, 2, 0, 1], ![2, 1, 1, 2, 1, 1, 2, 0]]

private def resolving : Finset (Fin 8) := {2, 3, 4, 6, 7}

private def obligations : Fin 5 → Fin 8 × Fin 8 :=
  ![(0, 3), (2, 5), (3, 1), (6, 5), (7, 0)]

private theorem rel : (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u) := by
  unfold R
  decide +kernel

private theorem distance_diagonal : ∀ u, distances u u = 0 := by
  decide +kernel

private theorem distance_bound : ∀ u v, distances u v ≤ 8 := by
  decide +kernel

private theorem distance_step : ∀ w u v, R u v → distances w u < 8 →
      distances w v < 8 ∧ distances w v ≤ distances w u + 1 := by
  unfold R
  decide +kernel

private theorem distance_predecessor : ∀ w v, w ≠ v → distances w v < 8 →
      ∃ u, R u v ∧ distances w u + 1 = distances w v := by
  unfold R
  decide +kernel

private theorem resolving_upper : ∀ u v, u ≠ v → ∃ w ∈ resolving, distances w u < distances w v := by
  decide +kernel

private theorem obligations_distinct : ∀ i, (obligations i).1 ≠ (obligations i).2 := by
  decide +kernel

private theorem obligations_disjoint : ∀ i j, i ≠ j → ∀ w : Fin 8,
    distances w (obligations i).1 < distances w (obligations i).2 →
      ¬ distances w (obligations j).1 < distances w (obligations j).2 := by
  decide +kernel

theorem realized : ∃ R : Fin 8 → Fin 8 → Prop,
    ((∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)) ∧
    sInf {m : ℕ | ∃ S : Finset (Fin 8), solidResolves (solidDist R) (S : Set (Fin 8)) ∧
      S.card = m} = 5 := by
  exact ⟨R, rel, solid_exact_of_certificate R distances
    (solidDist_table (by decide) R distances distance_diagonal distance_step distance_predecessor)
    distance_bound resolving (by decide) resolving_upper obligations obligations_distinct obligations_disjoint⟩

end Solid8x5

namespace Solid8x6

private def R := solidArc 8 ![254, 252, 32, 196, 44, 136, 180, 20]

private def distances : Fin 8 → Fin 8 → ℕ :=
  ![![0, 1, 1, 1, 1, 1, 1, 1], ![8, 0, 1, 1, 1, 1, 1, 1], ![8, 8, 0, 2, 3, 1, 3, 2], ![8, 8, 1, 0, 2, 2, 1, 1], ![8, 8, 1, 1, 0, 1, 2, 2], ![8, 8, 2, 1, 2, 0, 2, 1], ![8, 8, 1, 2, 1, 1, 0, 1], ![8, 8, 1, 2, 1, 2, 3, 0]]

private def resolving : Finset (Fin 8) := {0, 1, 3, 4, 5, 6}

private def obligations : Fin 6 → Fin 8 × Fin 8 :=
  ![(0, 7), (1, 7), (3, 5), (4, 7), (5, 2), (6, 7)]

private theorem rel : (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u) := by
  unfold R
  decide +kernel

private theorem distance_diagonal : ∀ u, distances u u = 0 := by
  decide +kernel

private theorem distance_bound : ∀ u v, distances u v ≤ 8 := by
  decide +kernel

private theorem distance_step : ∀ w u v, R u v → distances w u < 8 →
      distances w v < 8 ∧ distances w v ≤ distances w u + 1 := by
  unfold R
  decide +kernel

private theorem distance_predecessor : ∀ w v, w ≠ v → distances w v < 8 →
      ∃ u, R u v ∧ distances w u + 1 = distances w v := by
  unfold R
  decide +kernel

private theorem resolving_upper : ∀ u v, u ≠ v → ∃ w ∈ resolving, distances w u < distances w v := by
  decide +kernel

private theorem obligations_distinct : ∀ i, (obligations i).1 ≠ (obligations i).2 := by
  decide +kernel

private theorem obligations_disjoint : ∀ i j, i ≠ j → ∀ w : Fin 8,
    distances w (obligations i).1 < distances w (obligations i).2 →
      ¬ distances w (obligations j).1 < distances w (obligations j).2 := by
  decide +kernel

theorem realized : ∃ R : Fin 8 → Fin 8 → Prop,
    ((∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)) ∧
    sInf {m : ℕ | ∃ S : Finset (Fin 8), solidResolves (solidDist R) (S : Set (Fin 8)) ∧
      S.card = m} = 6 := by
  exact ⟨R, rel, solid_exact_of_certificate R distances
    (solidDist_table (by decide) R distances distance_diagonal distance_step distance_predecessor)
    distance_bound resolving (by decide) resolving_upper obligations obligations_distinct obligations_disjoint⟩

end Solid8x6

namespace Solid8x7

private def R := solidArc 8 ![254, 252, 24, 64, 200, 156, 36, 76]

private def distances : Fin 8 → Fin 8 → ℕ :=
  ![![0, 1, 1, 1, 1, 1, 1, 1], ![8, 0, 1, 1, 1, 1, 1, 1], ![8, 8, 0, 1, 1, 3, 2, 2], ![8, 8, 2, 0, 3, 2, 1, 3], ![8, 8, 2, 1, 0, 2, 1, 1], ![8, 8, 1, 1, 1, 0, 2, 1], ![8, 8, 1, 2, 2, 1, 0, 2], ![8, 8, 1, 1, 2, 2, 1, 0]]

private def resolving : Finset (Fin 8) := {0, 1, 2, 4, 5, 6, 7}

private def obligations : Fin 7 → Fin 8 × Fin 8 :=
  ![(0, 7), (1, 7), (3, 7), (4, 3), (5, 6), (6, 3), (7, 4)]

private theorem rel : (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u) := by
  unfold R
  decide +kernel

private theorem distance_diagonal : ∀ u, distances u u = 0 := by
  decide +kernel

private theorem distance_bound : ∀ u v, distances u v ≤ 8 := by
  decide +kernel

private theorem distance_step : ∀ w u v, R u v → distances w u < 8 →
      distances w v < 8 ∧ distances w v ≤ distances w u + 1 := by
  unfold R
  decide +kernel

private theorem distance_predecessor : ∀ w v, w ≠ v → distances w v < 8 →
      ∃ u, R u v ∧ distances w u + 1 = distances w v := by
  unfold R
  decide +kernel

private theorem resolving_upper : ∀ u v, u ≠ v → ∃ w ∈ resolving, distances w u < distances w v := by
  decide +kernel

private theorem obligations_distinct : ∀ i, (obligations i).1 ≠ (obligations i).2 := by
  decide +kernel

private theorem obligations_disjoint : ∀ i j, i ≠ j → ∀ w : Fin 8,
    distances w (obligations i).1 < distances w (obligations i).2 →
      ¬ distances w (obligations j).1 < distances w (obligations j).2 := by
  decide +kernel

theorem realized : ∃ R : Fin 8 → Fin 8 → Prop,
    ((∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)) ∧
    sInf {m : ℕ | ∃ S : Finset (Fin 8), solidResolves (solidDist R) (S : Set (Fin 8)) ∧
      S.card = m} = 7 := by
  exact ⟨R, rel, solid_exact_of_certificate R distances
    (solidDist_table (by decide) R distances distance_diagonal distance_step distance_predecessor)
    distance_bound resolving (by decide) resolving_upper obligations obligations_distinct obligations_disjoint⟩

end Solid8x7

namespace Solid8x8

private def R := solidArc 8 ![254, 252, 136, 112, 196, 212, 132, 8]

private def distances : Fin 8 → Fin 8 → ℕ :=
  ![![0, 1, 1, 1, 1, 1, 1, 1], ![8, 0, 1, 1, 1, 1, 1, 1], ![8, 8, 0, 1, 2, 2, 2, 1], ![8, 8, 2, 0, 1, 1, 1, 2], ![8, 8, 1, 2, 0, 3, 1, 1], ![8, 8, 1, 2, 1, 0, 1, 1], ![8, 8, 1, 2, 3, 3, 0, 1], ![8, 8, 3, 1, 2, 2, 2, 0]]

private def resolving : Finset (Fin 8) := {0, 1, 2, 3, 4, 5, 6, 7}

private def obligations : Fin 8 → Fin 8 × Fin 8 :=
  ![(0, 7), (1, 7), (2, 7), (3, 7), (4, 6), (5, 6), (6, 4), (7, 2)]

private theorem rel : (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u) := by
  unfold R
  decide +kernel

private theorem distance_diagonal : ∀ u, distances u u = 0 := by
  decide +kernel

private theorem distance_bound : ∀ u v, distances u v ≤ 8 := by
  decide +kernel

private theorem distance_step : ∀ w u v, R u v → distances w u < 8 →
      distances w v < 8 ∧ distances w v ≤ distances w u + 1 := by
  unfold R
  decide +kernel

private theorem distance_predecessor : ∀ w v, w ≠ v → distances w v < 8 →
      ∃ u, R u v ∧ distances w u + 1 = distances w v := by
  unfold R
  decide +kernel

private theorem resolving_upper : ∀ u v, u ≠ v → ∃ w ∈ resolving, distances w u < distances w v := by
  decide +kernel

private theorem obligations_distinct : ∀ i, (obligations i).1 ≠ (obligations i).2 := by
  decide +kernel

private theorem obligations_disjoint : ∀ i j, i ≠ j → ∀ w : Fin 8,
    distances w (obligations i).1 < distances w (obligations i).2 →
      ¬ distances w (obligations j).1 < distances w (obligations j).2 := by
  decide +kernel

theorem realized : ∃ R : Fin 8 → Fin 8 → Prop,
    ((∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)) ∧
    sInf {m : ℕ | ∃ S : Finset (Fin 8), solidResolves (solidDist R) (S : Set (Fin 8)) ∧
      S.card = m} = 8 := by
  exact ⟨R, rel, solid_exact_of_certificate R distances
    (solidDist_table (by decide) R distances distance_diagonal distance_step distance_predecessor)
    distance_bound resolving (by decide) resolving_upper obligations obligations_distinct obligations_disjoint⟩

end Solid8x8
