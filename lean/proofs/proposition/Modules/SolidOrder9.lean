import SolidMetricCertificate

namespace Solid9x5

private def R := solidArc 9 ![214, 224, 378, 307, 290, 65, 24, 124, 227]

private def distances : Fin 9 → Fin 9 → ℕ :=
  ![![0, 1, 1, 2, 1, 2, 1, 1, 2], ![2, 0, 2, 2, 2, 1, 1, 1, 3], ![2, 1, 0, 1, 1, 1, 1, 2, 1], ![1, 1, 2, 0, 1, 1, 2, 2, 1], ![2, 1, 3, 3, 0, 1, 2, 2, 1], ![1, 2, 2, 2, 2, 0, 1, 2, 3], ![2, 2, 3, 1, 1, 2, 0, 3, 2], ![2, 2, 1, 1, 1, 1, 1, 0, 2], ![1, 1, 2, 2, 2, 1, 1, 1, 0]]

private def resolving : Finset (Fin 9) := {0, 2, 3, 7, 8}

private def obligations : Fin 5 → Fin 9 × Fin 9 :=
  ![(0, 5), (2, 7), (3, 6), (7, 6), (8, 5)]

private theorem rel : (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u) := by
  unfold R
  decide +kernel

private theorem distance_diagonal : ∀ u, distances u u = 0 := by
  decide +kernel

private theorem distance_bound : ∀ u v, distances u v ≤ 9 := by
  decide +kernel

private theorem distance_step : ∀ w u v, R u v → distances w u < 9 →
      distances w v < 9 ∧ distances w v ≤ distances w u + 1 := by
  unfold R
  decide +kernel

private theorem distance_predecessor : ∀ w v, w ≠ v → distances w v < 9 →
      ∃ u, R u v ∧ distances w u + 1 = distances w v := by
  unfold R
  decide +kernel

private theorem resolving_upper : ∀ u v, u ≠ v → ∃ w ∈ resolving, distances w u < distances w v := by
  decide +kernel

private theorem obligations_distinct : ∀ i, (obligations i).1 ≠ (obligations i).2 := by
  decide +kernel

private theorem obligations_disjoint : ∀ i j, i ≠ j → ∀ w : Fin 9,
    distances w (obligations i).1 < distances w (obligations i).2 →
      ¬ distances w (obligations j).1 < distances w (obligations j).2 := by
  decide +kernel

theorem realized : ∃ R : Fin 9 → Fin 9 → Prop,
    ((∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)) ∧
    sInf {m : ℕ | ∃ S : Finset (Fin 9), solidResolves (solidDist R) (S : Set (Fin 9)) ∧
      S.card = m} = 5 := by
  exact ⟨R, rel, solid_exact_of_certificate R distances
    (solidDist_table (by decide) R distances distance_diagonal distance_step distance_predecessor)
    distance_bound resolving (by decide) resolving_upper obligations obligations_distinct obligations_disjoint⟩

end Solid9x5

namespace Solid9x6

private def R := solidArc 9 ![510, 260, 48, 214, 354, 202, 134, 278, 108]

private def distances : Fin 9 → Fin 9 → ℕ :=
  ![![0, 1, 1, 1, 1, 1, 1, 1, 1], ![9, 0, 1, 2, 2, 2, 2, 3, 1], ![9, 2, 0, 2, 1, 1, 2, 2, 2], ![9, 1, 1, 0, 1, 2, 1, 1, 2], ![9, 1, 2, 2, 0, 1, 1, 2, 1], ![9, 1, 2, 1, 2, 0, 1, 1, 2], ![9, 1, 1, 3, 2, 2, 0, 1, 2], ![9, 1, 1, 2, 1, 2, 2, 0, 1], ![9, 2, 1, 1, 2, 1, 1, 2, 0]]

private def resolving : Finset (Fin 9) := {0, 3, 4, 5, 7, 8}

private def obligations : Fin 6 → Fin 9 × Fin 9 :=
  ![(0, 8), (1, 4), (3, 6), (4, 2), (7, 6), (8, 1)]

private theorem rel : (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u) := by
  unfold R
  decide +kernel

private theorem distance_diagonal : ∀ u, distances u u = 0 := by
  decide +kernel

private theorem distance_bound : ∀ u v, distances u v ≤ 9 := by
  decide +kernel

private theorem distance_step : ∀ w u v, R u v → distances w u < 9 →
      distances w v < 9 ∧ distances w v ≤ distances w u + 1 := by
  unfold R
  decide +kernel

private theorem distance_predecessor : ∀ w v, w ≠ v → distances w v < 9 →
      ∃ u, R u v ∧ distances w u + 1 = distances w v := by
  unfold R
  decide +kernel

private theorem resolving_upper : ∀ u v, u ≠ v → ∃ w ∈ resolving, distances w u < distances w v := by
  decide +kernel

private theorem obligations_distinct : ∀ i, (obligations i).1 ≠ (obligations i).2 := by
  decide +kernel

private theorem obligations_disjoint : ∀ i j, i ≠ j → ∀ w : Fin 9,
    distances w (obligations i).1 < distances w (obligations i).2 →
      ¬ distances w (obligations j).1 < distances w (obligations j).2 := by
  decide +kernel

theorem realized : ∃ R : Fin 9 → Fin 9 → Prop,
    ((∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)) ∧
    sInf {m : ℕ | ∃ S : Finset (Fin 9), solidResolves (solidDist R) (S : Set (Fin 9)) ∧
      S.card = m} = 6 := by
  exact ⟨R, rel, solid_exact_of_certificate R distances
    (solidDist_table (by decide) R distances distance_diagonal distance_step distance_predecessor)
    distance_bound resolving (by decide) resolving_upper obligations obligations_distinct obligations_disjoint⟩

end Solid9x6

namespace Solid9x7

private def R := solidArc 9 ![510, 508, 504, 64, 392, 88, 272, 360, 40]

private def distances : Fin 9 → Fin 9 → ℕ :=
  ![![0, 1, 1, 1, 1, 1, 1, 1, 1], ![9, 0, 1, 1, 1, 1, 1, 1, 1], ![9, 9, 0, 1, 1, 1, 1, 1, 1], ![9, 9, 9, 0, 2, 3, 1, 3, 2], ![9, 9, 9, 1, 0, 2, 2, 1, 1], ![9, 9, 9, 1, 1, 0, 1, 2, 2], ![9, 9, 9, 2, 1, 2, 0, 2, 1], ![9, 9, 9, 1, 2, 1, 1, 0, 1], ![9, 9, 9, 1, 2, 1, 2, 3, 0]]

private def resolving : Finset (Fin 9) := {0, 1, 2, 4, 5, 6, 7}

private def obligations : Fin 7 → Fin 9 × Fin 9 :=
  ![(0, 8), (1, 8), (2, 8), (4, 6), (5, 8), (6, 3), (7, 8)]

private theorem rel : (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u) := by
  unfold R
  decide +kernel

private theorem distance_diagonal : ∀ u, distances u u = 0 := by
  decide +kernel

private theorem distance_bound : ∀ u v, distances u v ≤ 9 := by
  decide +kernel

private theorem distance_step : ∀ w u v, R u v → distances w u < 9 →
      distances w v < 9 ∧ distances w v ≤ distances w u + 1 := by
  unfold R
  decide +kernel

private theorem distance_predecessor : ∀ w v, w ≠ v → distances w v < 9 →
      ∃ u, R u v ∧ distances w u + 1 = distances w v := by
  unfold R
  decide +kernel

private theorem resolving_upper : ∀ u v, u ≠ v → ∃ w ∈ resolving, distances w u < distances w v := by
  decide +kernel

private theorem obligations_distinct : ∀ i, (obligations i).1 ≠ (obligations i).2 := by
  decide +kernel

private theorem obligations_disjoint : ∀ i j, i ≠ j → ∀ w : Fin 9,
    distances w (obligations i).1 < distances w (obligations i).2 →
      ¬ distances w (obligations j).1 < distances w (obligations j).2 := by
  decide +kernel

theorem realized : ∃ R : Fin 9 → Fin 9 → Prop,
    ((∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)) ∧
    sInf {m : ℕ | ∃ S : Finset (Fin 9), solidResolves (solidDist R) (S : Set (Fin 9)) ∧
      S.card = m} = 7 := by
  exact ⟨R, rel, solid_exact_of_certificate R distances
    (solidDist_table (by decide) R distances distance_diagonal distance_step distance_predecessor)
    distance_bound resolving (by decide) resolving_upper obligations obligations_distinct obligations_disjoint⟩

end Solid9x7

namespace Solid9x8

private def R := solidArc 9 ![510, 508, 504, 48, 128, 400, 312, 72, 152]

private def distances : Fin 9 → Fin 9 → ℕ :=
  ![![0, 1, 1, 1, 1, 1, 1, 1, 1], ![9, 0, 1, 1, 1, 1, 1, 1, 1], ![9, 9, 0, 1, 1, 1, 1, 1, 1], ![9, 9, 9, 0, 1, 1, 3, 2, 2], ![9, 9, 9, 2, 0, 3, 2, 1, 3], ![9, 9, 9, 2, 1, 0, 2, 1, 1], ![9, 9, 9, 1, 1, 1, 0, 2, 1], ![9, 9, 9, 1, 2, 2, 1, 0, 2], ![9, 9, 9, 1, 1, 2, 2, 1, 0]]

private def resolving : Finset (Fin 9) := {0, 1, 2, 3, 5, 6, 7, 8}

private def obligations : Fin 8 → Fin 9 × Fin 9 :=
  ![(0, 8), (1, 8), (2, 8), (4, 8), (5, 4), (6, 7), (7, 4), (8, 5)]

private theorem rel : (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u) := by
  unfold R
  decide +kernel

private theorem distance_diagonal : ∀ u, distances u u = 0 := by
  decide +kernel

private theorem distance_bound : ∀ u v, distances u v ≤ 9 := by
  decide +kernel

private theorem distance_step : ∀ w u v, R u v → distances w u < 9 →
      distances w v < 9 ∧ distances w v ≤ distances w u + 1 := by
  unfold R
  decide +kernel

private theorem distance_predecessor : ∀ w v, w ≠ v → distances w v < 9 →
      ∃ u, R u v ∧ distances w u + 1 = distances w v := by
  unfold R
  decide +kernel

private theorem resolving_upper : ∀ u v, u ≠ v → ∃ w ∈ resolving, distances w u < distances w v := by
  decide +kernel

private theorem obligations_distinct : ∀ i, (obligations i).1 ≠ (obligations i).2 := by
  decide +kernel

private theorem obligations_disjoint : ∀ i j, i ≠ j → ∀ w : Fin 9,
    distances w (obligations i).1 < distances w (obligations i).2 →
      ¬ distances w (obligations j).1 < distances w (obligations j).2 := by
  decide +kernel

theorem realized : ∃ R : Fin 9 → Fin 9 → Prop,
    ((∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)) ∧
    sInf {m : ℕ | ∃ S : Finset (Fin 9), solidResolves (solidDist R) (S : Set (Fin 9)) ∧
      S.card = m} = 8 := by
  exact ⟨R, rel, solid_exact_of_certificate R distances
    (solidDist_table (by decide) R distances distance_diagonal distance_step distance_predecessor)
    distance_bound resolving (by decide) resolving_upper obligations obligations_distinct obligations_disjoint⟩

end Solid9x8

namespace Solid9x9

private def R := solidArc 9 ![510, 508, 504, 272, 224, 392, 424, 264, 16]

private def distances : Fin 9 → Fin 9 → ℕ :=
  ![![0, 1, 1, 1, 1, 1, 1, 1, 1], ![9, 0, 1, 1, 1, 1, 1, 1, 1], ![9, 9, 0, 1, 1, 1, 1, 1, 1], ![9, 9, 9, 0, 1, 2, 2, 2, 1], ![9, 9, 9, 2, 0, 1, 1, 1, 2], ![9, 9, 9, 1, 2, 0, 3, 1, 1], ![9, 9, 9, 1, 2, 1, 0, 1, 1], ![9, 9, 9, 1, 2, 3, 3, 0, 1], ![9, 9, 9, 3, 1, 2, 2, 2, 0]]

private def resolving : Finset (Fin 9) := {0, 1, 2, 3, 4, 5, 6, 7, 8}

private def obligations : Fin 9 → Fin 9 × Fin 9 :=
  ![(0, 8), (1, 8), (2, 8), (3, 8), (4, 8), (5, 7), (6, 7), (7, 5), (8, 3)]

private theorem rel : (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u) := by
  unfold R
  decide +kernel

private theorem distance_diagonal : ∀ u, distances u u = 0 := by
  decide +kernel

private theorem distance_bound : ∀ u v, distances u v ≤ 9 := by
  decide +kernel

private theorem distance_step : ∀ w u v, R u v → distances w u < 9 →
      distances w v < 9 ∧ distances w v ≤ distances w u + 1 := by
  unfold R
  decide +kernel

private theorem distance_predecessor : ∀ w v, w ≠ v → distances w v < 9 →
      ∃ u, R u v ∧ distances w u + 1 = distances w v := by
  unfold R
  decide +kernel

private theorem resolving_upper : ∀ u v, u ≠ v → ∃ w ∈ resolving, distances w u < distances w v := by
  decide +kernel

private theorem obligations_distinct : ∀ i, (obligations i).1 ≠ (obligations i).2 := by
  decide +kernel

private theorem obligations_disjoint : ∀ i j, i ≠ j → ∀ w : Fin 9,
    distances w (obligations i).1 < distances w (obligations i).2 →
      ¬ distances w (obligations j).1 < distances w (obligations j).2 := by
  decide +kernel

theorem realized : ∃ R : Fin 9 → Fin 9 → Prop,
    ((∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)) ∧
    sInf {m : ℕ | ∃ S : Finset (Fin 9), solidResolves (solidDist R) (S : Set (Fin 9)) ∧
      S.card = m} = 9 := by
  exact ⟨R, rel, solid_exact_of_certificate R distances
    (solidDist_table (by decide) R distances distance_diagonal distance_step distance_predecessor)
    distance_bound resolving (by decide) resolving_upper obligations obligations_distinct obligations_disjoint⟩

end Solid9x9
