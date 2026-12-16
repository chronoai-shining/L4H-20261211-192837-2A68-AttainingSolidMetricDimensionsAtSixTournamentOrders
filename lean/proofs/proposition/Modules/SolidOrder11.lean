import SolidMetricCertificate

namespace Solid11x6

private def R := solidArc 11 ![2046, 1860, 1448, 546, 206, 1682, 556, 842, 632, 1044, 472]

private def distances : Fin 11 → Fin 11 → ℕ :=
  ![![0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![11, 0, 1, 2, 2, 2, 1, 2, 1, 1, 1], ![11, 2, 0, 1, 2, 1, 2, 1, 1, 2, 1], ![11, 1, 2, 0, 2, 1, 2, 2, 2, 1, 2], ![11, 1, 1, 1, 0, 2, 1, 1, 2, 2, 2], ![11, 1, 2, 2, 1, 0, 2, 1, 2, 1, 1], ![11, 2, 1, 1, 2, 1, 0, 2, 2, 1, 2], ![11, 1, 2, 1, 2, 2, 1, 0, 1, 1, 2], ![11, 2, 2, 1, 1, 1, 1, 2, 0, 1, 2], ![11, 2, 1, 2, 1, 2, 2, 2, 2, 0, 1], ![11, 2, 2, 1, 1, 2, 1, 1, 1, 2, 0]]

private def resolving : Finset (Fin 11) := {0, 1, 2, 4, 5, 8}

private def obligations : Fin 6 → Fin 11 × Fin 11 :=
  ![(0, 10), (1, 7), (2, 6), (5, 3), (6, 1), (7, 10)]

private theorem rel : (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u) := by
  unfold R
  decide +kernel

private theorem distance_diagonal : ∀ u, distances u u = 0 := by
  decide +kernel

private theorem distance_bound : ∀ u v, distances u v ≤ 11 := by
  decide +kernel

private theorem distance_step : ∀ w u v, R u v → distances w u < 11 →
      distances w v < 11 ∧ distances w v ≤ distances w u + 1 := by
  unfold R
  decide +kernel

private theorem distance_predecessor : ∀ w v, w ≠ v → distances w v < 11 →
      ∃ u, R u v ∧ distances w u + 1 = distances w v := by
  unfold R
  decide +kernel

private theorem resolving_upper : ∀ u v, u ≠ v → ∃ w ∈ resolving, distances w u < distances w v := by
  decide +kernel

private theorem obligations_distinct : ∀ i, (obligations i).1 ≠ (obligations i).2 := by
  decide +kernel

private theorem obligations_disjoint : ∀ i j, i ≠ j → ∀ w : Fin 11,
    distances w (obligations i).1 < distances w (obligations i).2 →
      ¬ distances w (obligations j).1 < distances w (obligations j).2 := by
  decide +kernel

theorem realized : ∃ R : Fin 11 → Fin 11 → Prop,
    ((∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)) ∧
    sInf {m : ℕ | ∃ S : Finset (Fin 11), solidResolves (solidDist R) (S : Set (Fin 11)) ∧
      S.card = m} = 6 := by
  exact ⟨R, rel, solid_exact_of_certificate R distances
    (solidDist_table (by decide) R distances distance_diagonal distance_step distance_predecessor)
    distance_bound resolving (by decide) resolving_upper obligations obligations_distinct obligations_disjoint⟩

end Solid11x6

namespace Solid11x7

private def R := solidArc 11 ![2046, 2044, 856, 896, 1512, 1228, 1160, 260, 96, 496, 908]

private def distances : Fin 11 → Fin 11 → ℕ :=
  ![![0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![11, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![11, 11, 0, 1, 1, 2, 1, 2, 1, 1, 2], ![11, 11, 2, 0, 2, 2, 2, 1, 1, 1, 3], ![11, 11, 2, 1, 0, 1, 1, 1, 1, 2, 1], ![11, 11, 1, 1, 2, 0, 1, 1, 2, 2, 1], ![11, 11, 2, 1, 3, 3, 0, 1, 2, 2, 1], ![11, 11, 1, 2, 2, 2, 2, 0, 1, 2, 3], ![11, 11, 2, 2, 3, 1, 1, 2, 0, 3, 2], ![11, 11, 2, 2, 1, 1, 1, 1, 1, 0, 2], ![11, 11, 1, 1, 2, 2, 2, 1, 1, 1, 0]]

private def resolving : Finset (Fin 11) := {0, 1, 2, 4, 5, 9, 10}

private def obligations : Fin 7 → Fin 11 × Fin 11 :=
  ![(0, 10), (1, 10), (2, 7), (4, 9), (5, 8), (9, 8), (10, 7)]

private theorem rel : (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u) := by
  unfold R
  decide +kernel

private theorem distance_diagonal : ∀ u, distances u u = 0 := by
  decide +kernel

private theorem distance_bound : ∀ u v, distances u v ≤ 11 := by
  decide +kernel

private theorem distance_step : ∀ w u v, R u v → distances w u < 11 →
      distances w v < 11 ∧ distances w v ≤ distances w u + 1 := by
  unfold R
  decide +kernel

private theorem distance_predecessor : ∀ w v, w ≠ v → distances w v < 11 →
      ∃ u, R u v ∧ distances w u + 1 = distances w v := by
  unfold R
  decide +kernel

private theorem resolving_upper : ∀ u v, u ≠ v → ∃ w ∈ resolving, distances w u < distances w v := by
  decide +kernel

private theorem obligations_distinct : ∀ i, (obligations i).1 ≠ (obligations i).2 := by
  decide +kernel

private theorem obligations_disjoint : ∀ i j, i ≠ j → ∀ w : Fin 11,
    distances w (obligations i).1 < distances w (obligations i).2 →
      ¬ distances w (obligations j).1 < distances w (obligations j).2 := by
  decide +kernel

theorem realized : ∃ R : Fin 11 → Fin 11 → Prop,
    ((∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)) ∧
    sInf {m : ℕ | ∃ S : Finset (Fin 11), solidResolves (solidDist R) (S : Set (Fin 11)) ∧
      S.card = m} = 7 := by
  exact ⟨R, rel, solid_exact_of_certificate R distances
    (solidDist_table (by decide) R distances distance_diagonal distance_step distance_predecessor)
    distance_bound resolving (by decide) resolving_upper obligations obligations_distinct obligations_disjoint⟩

end Solid11x7

namespace Solid11x8

private def R := solidArc 11 ![2046, 2044, 2040, 1040, 192, 856, 1416, 808, 536, 1112, 432]

private def distances : Fin 11 → Fin 11 → ℕ :=
  ![![0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![11, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![11, 11, 0, 1, 1, 1, 1, 1, 1, 1, 1], ![11, 11, 11, 0, 1, 2, 2, 2, 2, 3, 1], ![11, 11, 11, 2, 0, 2, 1, 1, 2, 2, 2], ![11, 11, 11, 1, 1, 0, 1, 2, 1, 1, 2], ![11, 11, 11, 1, 2, 2, 0, 1, 1, 2, 1], ![11, 11, 11, 1, 2, 1, 2, 0, 1, 1, 2], ![11, 11, 11, 1, 1, 3, 2, 2, 0, 1, 2], ![11, 11, 11, 1, 1, 2, 1, 2, 2, 0, 1], ![11, 11, 11, 2, 1, 1, 2, 1, 1, 2, 0]]

private def resolving : Finset (Fin 11) := {0, 1, 2, 5, 6, 7, 9, 10}

private def obligations : Fin 8 → Fin 11 × Fin 11 :=
  ![(0, 10), (1, 10), (2, 10), (3, 6), (5, 8), (6, 4), (9, 8), (10, 3)]

private theorem rel : (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u) := by
  unfold R
  decide +kernel

private theorem distance_diagonal : ∀ u, distances u u = 0 := by
  decide +kernel

private theorem distance_bound : ∀ u v, distances u v ≤ 11 := by
  decide +kernel

private theorem distance_step : ∀ w u v, R u v → distances w u < 11 →
      distances w v < 11 ∧ distances w v ≤ distances w u + 1 := by
  unfold R
  decide +kernel

private theorem distance_predecessor : ∀ w v, w ≠ v → distances w v < 11 →
      ∃ u, R u v ∧ distances w u + 1 = distances w v := by
  unfold R
  decide +kernel

private theorem resolving_upper : ∀ u v, u ≠ v → ∃ w ∈ resolving, distances w u < distances w v := by
  decide +kernel

private theorem obligations_distinct : ∀ i, (obligations i).1 ≠ (obligations i).2 := by
  decide +kernel

private theorem obligations_disjoint : ∀ i j, i ≠ j → ∀ w : Fin 11,
    distances w (obligations i).1 < distances w (obligations i).2 →
      ¬ distances w (obligations j).1 < distances w (obligations j).2 := by
  decide +kernel

theorem realized : ∃ R : Fin 11 → Fin 11 → Prop,
    ((∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)) ∧
    sInf {m : ℕ | ∃ S : Finset (Fin 11), solidResolves (solidDist R) (S : Set (Fin 11)) ∧
      S.card = m} = 8 := by
  exact ⟨R, rel, solid_exact_of_certificate R distances
    (solidDist_table (by decide) R distances distance_diagonal distance_step distance_predecessor)
    distance_bound resolving (by decide) resolving_upper obligations obligations_distinct obligations_disjoint⟩

end Solid11x8

namespace Solid11x9

private def R := solidArc 11 ![2046, 2044, 2040, 2032, 2016, 256, 1568, 352, 1088, 1440, 160]

private def distances : Fin 11 → Fin 11 → ℕ :=
  ![![0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![11, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![11, 11, 0, 1, 1, 1, 1, 1, 1, 1, 1], ![11, 11, 11, 0, 1, 1, 1, 1, 1, 1, 1], ![11, 11, 11, 11, 0, 1, 1, 1, 1, 1, 1], ![11, 11, 11, 11, 11, 0, 2, 3, 1, 3, 2], ![11, 11, 11, 11, 11, 1, 0, 2, 2, 1, 1], ![11, 11, 11, 11, 11, 1, 1, 0, 1, 2, 2], ![11, 11, 11, 11, 11, 2, 1, 2, 0, 2, 1], ![11, 11, 11, 11, 11, 1, 2, 1, 1, 0, 1], ![11, 11, 11, 11, 11, 1, 2, 1, 2, 3, 0]]

private def resolving : Finset (Fin 11) := {0, 1, 2, 3, 4, 6, 7, 8, 9}

private def obligations : Fin 9 → Fin 11 × Fin 11 :=
  ![(0, 10), (1, 10), (2, 10), (3, 10), (4, 10), (6, 8), (7, 10), (8, 5), (9, 10)]

private theorem rel : (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u) := by
  unfold R
  decide +kernel

private theorem distance_diagonal : ∀ u, distances u u = 0 := by
  decide +kernel

private theorem distance_bound : ∀ u v, distances u v ≤ 11 := by
  decide +kernel

private theorem distance_step : ∀ w u v, R u v → distances w u < 11 →
      distances w v < 11 ∧ distances w v ≤ distances w u + 1 := by
  unfold R
  decide +kernel

private theorem distance_predecessor : ∀ w v, w ≠ v → distances w v < 11 →
      ∃ u, R u v ∧ distances w u + 1 = distances w v := by
  unfold R
  decide +kernel

private theorem resolving_upper : ∀ u v, u ≠ v → ∃ w ∈ resolving, distances w u < distances w v := by
  decide +kernel

private theorem obligations_distinct : ∀ i, (obligations i).1 ≠ (obligations i).2 := by
  decide +kernel

private theorem obligations_disjoint : ∀ i j, i ≠ j → ∀ w : Fin 11,
    distances w (obligations i).1 < distances w (obligations i).2 →
      ¬ distances w (obligations j).1 < distances w (obligations j).2 := by
  decide +kernel

theorem realized : ∃ R : Fin 11 → Fin 11 → Prop,
    ((∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)) ∧
    sInf {m : ℕ | ∃ S : Finset (Fin 11), solidResolves (solidDist R) (S : Set (Fin 11)) ∧
      S.card = m} = 9 := by
  exact ⟨R, rel, solid_exact_of_certificate R distances
    (solidDist_table (by decide) R distances distance_diagonal distance_step distance_predecessor)
    distance_bound resolving (by decide) resolving_upper obligations obligations_distinct obligations_disjoint⟩

end Solid11x9

namespace Solid11x10

private def R := solidArc 11 ![2046, 2044, 2040, 2032, 2016, 192, 512, 1600, 1248, 288, 608]

private def distances : Fin 11 → Fin 11 → ℕ :=
  ![![0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![11, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![11, 11, 0, 1, 1, 1, 1, 1, 1, 1, 1], ![11, 11, 11, 0, 1, 1, 1, 1, 1, 1, 1], ![11, 11, 11, 11, 0, 1, 1, 1, 1, 1, 1], ![11, 11, 11, 11, 11, 0, 1, 1, 3, 2, 2], ![11, 11, 11, 11, 11, 2, 0, 3, 2, 1, 3], ![11, 11, 11, 11, 11, 2, 1, 0, 2, 1, 1], ![11, 11, 11, 11, 11, 1, 1, 1, 0, 2, 1], ![11, 11, 11, 11, 11, 1, 2, 2, 1, 0, 2], ![11, 11, 11, 11, 11, 1, 1, 2, 2, 1, 0]]

private def resolving : Finset (Fin 11) := {0, 1, 2, 3, 4, 5, 7, 8, 9, 10}

private def obligations : Fin 10 → Fin 11 × Fin 11 :=
  ![(0, 10), (1, 10), (2, 10), (3, 10), (4, 10), (6, 10), (7, 6), (8, 9), (9, 6), (10, 7)]

private theorem rel : (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u) := by
  unfold R
  decide +kernel

private theorem distance_diagonal : ∀ u, distances u u = 0 := by
  decide +kernel

private theorem distance_bound : ∀ u v, distances u v ≤ 11 := by
  decide +kernel

private theorem distance_step : ∀ w u v, R u v → distances w u < 11 →
      distances w v < 11 ∧ distances w v ≤ distances w u + 1 := by
  unfold R
  decide +kernel

private theorem distance_predecessor : ∀ w v, w ≠ v → distances w v < 11 →
      ∃ u, R u v ∧ distances w u + 1 = distances w v := by
  unfold R
  decide +kernel

private theorem resolving_upper : ∀ u v, u ≠ v → ∃ w ∈ resolving, distances w u < distances w v := by
  decide +kernel

private theorem obligations_distinct : ∀ i, (obligations i).1 ≠ (obligations i).2 := by
  decide +kernel

private theorem obligations_disjoint : ∀ i j, i ≠ j → ∀ w : Fin 11,
    distances w (obligations i).1 < distances w (obligations i).2 →
      ¬ distances w (obligations j).1 < distances w (obligations j).2 := by
  decide +kernel

theorem realized : ∃ R : Fin 11 → Fin 11 → Prop,
    ((∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)) ∧
    sInf {m : ℕ | ∃ S : Finset (Fin 11), solidResolves (solidDist R) (S : Set (Fin 11)) ∧
      S.card = m} = 10 := by
  exact ⟨R, rel, solid_exact_of_certificate R distances
    (solidDist_table (by decide) R distances distance_diagonal distance_step distance_predecessor)
    distance_bound resolving (by decide) resolving_upper obligations obligations_distinct obligations_disjoint⟩

end Solid11x10

namespace Solid11x11

private def R := solidArc 11 ![2046, 2044, 2040, 2032, 2016, 1088, 896, 1568, 1696, 1056, 64]

private def distances : Fin 11 → Fin 11 → ℕ :=
  ![![0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![11, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![11, 11, 0, 1, 1, 1, 1, 1, 1, 1, 1], ![11, 11, 11, 0, 1, 1, 1, 1, 1, 1, 1], ![11, 11, 11, 11, 0, 1, 1, 1, 1, 1, 1], ![11, 11, 11, 11, 11, 0, 1, 2, 2, 2, 1], ![11, 11, 11, 11, 11, 2, 0, 1, 1, 1, 2], ![11, 11, 11, 11, 11, 1, 2, 0, 3, 1, 1], ![11, 11, 11, 11, 11, 1, 2, 1, 0, 1, 1], ![11, 11, 11, 11, 11, 1, 2, 3, 3, 0, 1], ![11, 11, 11, 11, 11, 3, 1, 2, 2, 2, 0]]

private def resolving : Finset (Fin 11) := {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10}

private def obligations : Fin 11 → Fin 11 × Fin 11 :=
  ![(0, 10), (1, 10), (2, 10), (3, 10), (4, 10), (5, 10), (6, 10), (7, 9), (8, 9), (9, 7), (10, 5)]

private theorem rel : (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u) := by
  unfold R
  decide +kernel

private theorem distance_diagonal : ∀ u, distances u u = 0 := by
  decide +kernel

private theorem distance_bound : ∀ u v, distances u v ≤ 11 := by
  decide +kernel

private theorem distance_step : ∀ w u v, R u v → distances w u < 11 →
      distances w v < 11 ∧ distances w v ≤ distances w u + 1 := by
  unfold R
  decide +kernel

private theorem distance_predecessor : ∀ w v, w ≠ v → distances w v < 11 →
      ∃ u, R u v ∧ distances w u + 1 = distances w v := by
  unfold R
  decide +kernel

private theorem resolving_upper : ∀ u v, u ≠ v → ∃ w ∈ resolving, distances w u < distances w v := by
  decide +kernel

private theorem obligations_distinct : ∀ i, (obligations i).1 ≠ (obligations i).2 := by
  decide +kernel

private theorem obligations_disjoint : ∀ i j, i ≠ j → ∀ w : Fin 11,
    distances w (obligations i).1 < distances w (obligations i).2 →
      ¬ distances w (obligations j).1 < distances w (obligations j).2 := by
  decide +kernel

theorem realized : ∃ R : Fin 11 → Fin 11 → Prop,
    ((∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)) ∧
    sInf {m : ℕ | ∃ S : Finset (Fin 11), solidResolves (solidDist R) (S : Set (Fin 11)) ∧
      S.card = m} = 11 := by
  exact ⟨R, rel, solid_exact_of_certificate R distances
    (solidDist_table (by decide) R distances distance_diagonal distance_step distance_predecessor)
    distance_bound resolving (by decide) resolving_upper obligations obligations_distinct obligations_disjoint⟩

end Solid11x11
