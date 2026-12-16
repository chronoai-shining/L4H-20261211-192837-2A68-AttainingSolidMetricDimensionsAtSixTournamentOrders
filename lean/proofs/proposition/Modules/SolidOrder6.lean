import SolidMetricCertificate

namespace Solid6x4

private def R := solidArc 6 ![8, 49, 11, 34, 45, 5]

private def distances : Fin 6 → Fin 6 → ℕ :=
  ![![0, 2, 3, 1, 3, 2], ![1, 0, 2, 2, 1, 1], ![1, 1, 0, 1, 2, 2], ![2, 1, 2, 0, 2, 1], ![1, 2, 1, 1, 0, 1], ![1, 2, 1, 2, 3, 0]]

private def resolving : Finset (Fin 6) := {1, 2, 3, 4}

private def obligations : Fin 4 → Fin 6 × Fin 6 :=
  ![(1, 3), (2, 5), (3, 0), (4, 5)]

private theorem rel : (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u) := by
  unfold R
  decide +kernel

private theorem distance_diagonal : ∀ u, distances u u = 0 := by
  decide +kernel

private theorem distance_bound : ∀ u v, distances u v ≤ 6 := by
  decide +kernel

private theorem distance_step : ∀ w u v, R u v → distances w u < 6 →
      distances w v < 6 ∧ distances w v ≤ distances w u + 1 := by
  unfold R
  decide +kernel

private theorem distance_predecessor : ∀ w v, w ≠ v → distances w v < 6 →
      ∃ u, R u v ∧ distances w u + 1 = distances w v := by
  unfold R
  decide +kernel

private theorem resolving_upper : ∀ u v, u ≠ v → ∃ w ∈ resolving, distances w u < distances w v := by
  decide +kernel

private theorem obligations_distinct : ∀ i, (obligations i).1 ≠ (obligations i).2 := by
  decide +kernel

private theorem obligations_disjoint : ∀ i j, i ≠ j → ∀ w : Fin 6,
    distances w (obligations i).1 < distances w (obligations i).2 →
      ¬ distances w (obligations j).1 < distances w (obligations j).2 := by
  decide +kernel

theorem realized : ∃ R : Fin 6 → Fin 6 → Prop,
    ((∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)) ∧
    sInf {m : ℕ | ∃ S : Finset (Fin 6), solidResolves (solidDist R) (S : Set (Fin 6)) ∧
      S.card = m} = 4 := by
  exact ⟨R, rel, solid_exact_of_certificate R distances
    (solidDist_table (by decide) R distances distance_diagonal distance_step distance_predecessor)
    distance_bound resolving (by decide) resolving_upper obligations obligations_distinct obligations_disjoint⟩

end Solid6x4

namespace Solid6x5

private def R := solidArc 6 ![6, 16, 50, 39, 9, 19]

private def distances : Fin 6 → Fin 6 → ℕ :=
  ![![0, 1, 1, 3, 2, 2], ![2, 0, 3, 2, 1, 3], ![2, 1, 0, 2, 1, 1], ![1, 1, 1, 0, 2, 1], ![1, 2, 2, 1, 0, 2], ![1, 1, 2, 2, 1, 0]]

private def resolving : Finset (Fin 6) := {0, 2, 3, 4, 5}

private def obligations : Fin 5 → Fin 6 × Fin 6 :=
  ![(1, 5), (2, 1), (3, 4), (4, 1), (5, 2)]

private theorem rel : (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u) := by
  unfold R
  decide +kernel

private theorem distance_diagonal : ∀ u, distances u u = 0 := by
  decide +kernel

private theorem distance_bound : ∀ u v, distances u v ≤ 6 := by
  decide +kernel

private theorem distance_step : ∀ w u v, R u v → distances w u < 6 →
      distances w v < 6 ∧ distances w v ≤ distances w u + 1 := by
  unfold R
  decide +kernel

private theorem distance_predecessor : ∀ w v, w ≠ v → distances w v < 6 →
      ∃ u, R u v ∧ distances w u + 1 = distances w v := by
  unfold R
  decide +kernel

private theorem resolving_upper : ∀ u v, u ≠ v → ∃ w ∈ resolving, distances w u < distances w v := by
  decide +kernel

private theorem obligations_distinct : ∀ i, (obligations i).1 ≠ (obligations i).2 := by
  decide +kernel

private theorem obligations_disjoint : ∀ i j, i ≠ j → ∀ w : Fin 6,
    distances w (obligations i).1 < distances w (obligations i).2 →
      ¬ distances w (obligations j).1 < distances w (obligations j).2 := by
  decide +kernel

theorem realized : ∃ R : Fin 6 → Fin 6 → Prop,
    ((∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)) ∧
    sInf {m : ℕ | ∃ S : Finset (Fin 6), solidResolves (solidDist R) (S : Set (Fin 6)) ∧
      S.card = m} = 5 := by
  exact ⟨R, rel, solid_exact_of_certificate R distances
    (solidDist_table (by decide) R distances distance_diagonal distance_step distance_predecessor)
    distance_bound resolving (by decide) resolving_upper obligations obligations_distinct obligations_disjoint⟩

end Solid6x5

namespace Solid6x6

private def R := solidArc 6 ![34, 28, 49, 53, 33, 2]

private def distances : Fin 6 → Fin 6 → ℕ :=
  ![![0, 1, 2, 2, 2, 1], ![2, 0, 1, 1, 1, 2], ![1, 2, 0, 3, 1, 1], ![1, 2, 1, 0, 1, 1], ![1, 2, 3, 3, 0, 1], ![3, 1, 2, 2, 2, 0]]

private def resolving : Finset (Fin 6) := {0, 1, 2, 3, 4, 5}

private def obligations : Fin 6 → Fin 6 × Fin 6 :=
  ![(0, 5), (1, 5), (2, 4), (3, 4), (4, 2), (5, 0)]

private theorem rel : (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u) := by
  unfold R
  decide +kernel

private theorem distance_diagonal : ∀ u, distances u u = 0 := by
  decide +kernel

private theorem distance_bound : ∀ u v, distances u v ≤ 6 := by
  decide +kernel

private theorem distance_step : ∀ w u v, R u v → distances w u < 6 →
      distances w v < 6 ∧ distances w v ≤ distances w u + 1 := by
  unfold R
  decide +kernel

private theorem distance_predecessor : ∀ w v, w ≠ v → distances w v < 6 →
      ∃ u, R u v ∧ distances w u + 1 = distances w v := by
  unfold R
  decide +kernel

private theorem resolving_upper : ∀ u v, u ≠ v → ∃ w ∈ resolving, distances w u < distances w v := by
  decide +kernel

private theorem obligations_distinct : ∀ i, (obligations i).1 ≠ (obligations i).2 := by
  decide +kernel

private theorem obligations_disjoint : ∀ i j, i ≠ j → ∀ w : Fin 6,
    distances w (obligations i).1 < distances w (obligations i).2 →
      ¬ distances w (obligations j).1 < distances w (obligations j).2 := by
  decide +kernel

theorem realized : ∃ R : Fin 6 → Fin 6 → Prop,
    ((∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)) ∧
    sInf {m : ℕ | ∃ S : Finset (Fin 6), solidResolves (solidDist R) (S : Set (Fin 6)) ∧
      S.card = m} = 6 := by
  exact ⟨R, rel, solid_exact_of_certificate R distances
    (solidDist_table (by decide) R distances distance_diagonal distance_step distance_predecessor)
    distance_bound resolving (by decide) resolving_upper obligations obligations_distinct obligations_disjoint⟩

end Solid6x6
