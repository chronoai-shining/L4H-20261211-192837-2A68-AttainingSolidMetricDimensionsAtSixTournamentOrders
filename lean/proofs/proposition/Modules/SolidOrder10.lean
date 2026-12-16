import SolidMetricCertificate

namespace Solid10x5

private def R := solidArc 10 ![930, 724, 273, 103, 841, 278, 421, 316, 522, 236]

private def distances : Fin 10 → Fin 10 → ℕ :=
  ![![0, 1, 2, 2, 2, 1, 2, 1, 1, 1], ![2, 0, 1, 2, 1, 2, 1, 1, 2, 1], ![1, 2, 0, 2, 1, 2, 2, 2, 1, 2], ![1, 1, 1, 0, 2, 1, 1, 2, 2, 2], ![1, 2, 2, 1, 0, 2, 1, 2, 1, 1], ![2, 1, 1, 2, 1, 0, 2, 2, 1, 2], ![1, 2, 1, 2, 2, 1, 0, 1, 1, 2], ![2, 2, 1, 1, 1, 1, 2, 0, 1, 2], ![2, 1, 2, 1, 2, 2, 2, 2, 0, 1], ![2, 2, 1, 1, 2, 1, 1, 1, 2, 0]]

private def resolving : Finset (Fin 10) := {0, 1, 3, 4, 7}

private def obligations : Fin 5 → Fin 10 × Fin 10 :=
  ![(0, 6), (1, 5), (4, 2), (5, 0), (6, 9)]

private theorem rel : (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u) := by
  unfold R
  decide +kernel

private theorem distance_diagonal : ∀ u, distances u u = 0 := by
  decide +kernel

private theorem distance_bound : ∀ u v, distances u v ≤ 10 := by
  decide +kernel

private theorem distance_step : ∀ w u v, R u v → distances w u < 10 →
      distances w v < 10 ∧ distances w v ≤ distances w u + 1 := by
  unfold R
  decide +kernel

private theorem distance_predecessor : ∀ w v, w ≠ v → distances w v < 10 →
      ∃ u, R u v ∧ distances w u + 1 = distances w v := by
  unfold R
  decide +kernel

private theorem resolving_upper : ∀ u v, u ≠ v → ∃ w ∈ resolving, distances w u < distances w v := by
  decide +kernel

private theorem obligations_distinct : ∀ i, (obligations i).1 ≠ (obligations i).2 := by
  decide +kernel

private theorem obligations_disjoint : ∀ i j, i ≠ j → ∀ w : Fin 10,
    distances w (obligations i).1 < distances w (obligations i).2 →
      ¬ distances w (obligations j).1 < distances w (obligations j).2 := by
  decide +kernel

theorem realized : ∃ R : Fin 10 → Fin 10 → Prop,
    ((∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)) ∧
    sInf {m : ℕ | ∃ S : Finset (Fin 10), solidResolves (solidDist R) (S : Set (Fin 10)) ∧
      S.card = m} = 5 := by
  exact ⟨R, rel, solid_exact_of_certificate R distances
    (solidDist_table (by decide) R distances distance_diagonal distance_step distance_predecessor)
    distance_bound resolving (by decide) resolving_upper obligations obligations_distinct obligations_disjoint⟩

end Solid10x5

namespace Solid10x6

private def R := solidArc 10 ![1022, 428, 448, 756, 614, 580, 130, 48, 248, 454]

private def distances : Fin 10 → Fin 10 → ℕ :=
  ![![0, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![10, 0, 1, 1, 2, 1, 2, 1, 1, 2], ![10, 2, 0, 2, 2, 2, 1, 1, 1, 3], ![10, 2, 1, 0, 1, 1, 1, 1, 2, 1], ![10, 1, 1, 2, 0, 1, 1, 2, 2, 1], ![10, 2, 1, 3, 3, 0, 1, 2, 2, 1], ![10, 1, 2, 2, 2, 2, 0, 1, 2, 3], ![10, 2, 2, 3, 1, 1, 2, 0, 3, 2], ![10, 2, 2, 1, 1, 1, 1, 1, 0, 2], ![10, 1, 1, 2, 2, 2, 1, 1, 1, 0]]

private def resolving : Finset (Fin 10) := {0, 1, 3, 4, 8, 9}

private def obligations : Fin 6 → Fin 10 × Fin 10 :=
  ![(0, 9), (1, 6), (3, 8), (4, 7), (8, 7), (9, 6)]

private theorem rel : (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u) := by
  unfold R
  decide +kernel

private theorem distance_diagonal : ∀ u, distances u u = 0 := by
  decide +kernel

private theorem distance_bound : ∀ u v, distances u v ≤ 10 := by
  decide +kernel

private theorem distance_step : ∀ w u v, R u v → distances w u < 10 →
      distances w v < 10 ∧ distances w v ≤ distances w u + 1 := by
  unfold R
  decide +kernel

private theorem distance_predecessor : ∀ w v, w ≠ v → distances w v < 10 →
      ∃ u, R u v ∧ distances w u + 1 = distances w v := by
  unfold R
  decide +kernel

private theorem resolving_upper : ∀ u v, u ≠ v → ∃ w ∈ resolving, distances w u < distances w v := by
  decide +kernel

private theorem obligations_distinct : ∀ i, (obligations i).1 ≠ (obligations i).2 := by
  decide +kernel

private theorem obligations_disjoint : ∀ i j, i ≠ j → ∀ w : Fin 10,
    distances w (obligations i).1 < distances w (obligations i).2 →
      ¬ distances w (obligations j).1 < distances w (obligations j).2 := by
  decide +kernel

theorem realized : ∃ R : Fin 10 → Fin 10 → Prop,
    ((∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)) ∧
    sInf {m : ℕ | ∃ S : Finset (Fin 10), solidResolves (solidDist R) (S : Set (Fin 10)) ∧
      S.card = m} = 6 := by
  exact ⟨R, rel, solid_exact_of_certificate R distances
    (solidDist_table (by decide) R distances distance_diagonal distance_step distance_predecessor)
    distance_bound resolving (by decide) resolving_upper obligations obligations_distinct obligations_disjoint⟩

end Solid10x6

namespace Solid10x7

private def R := solidArc 10 ![1022, 1020, 520, 96, 428, 708, 404, 268, 556, 216]

private def distances : Fin 10 → Fin 10 → ℕ :=
  ![![0, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![10, 0, 1, 1, 1, 1, 1, 1, 1, 1], ![10, 10, 0, 1, 2, 2, 2, 2, 3, 1], ![10, 10, 2, 0, 2, 1, 1, 2, 2, 2], ![10, 10, 1, 1, 0, 1, 2, 1, 1, 2], ![10, 10, 1, 2, 2, 0, 1, 1, 2, 1], ![10, 10, 1, 2, 1, 2, 0, 1, 1, 2], ![10, 10, 1, 1, 3, 2, 2, 0, 1, 2], ![10, 10, 1, 1, 2, 1, 2, 2, 0, 1], ![10, 10, 2, 1, 1, 2, 1, 1, 2, 0]]

private def resolving : Finset (Fin 10) := {0, 1, 4, 5, 6, 8, 9}

private def obligations : Fin 7 → Fin 10 × Fin 10 :=
  ![(0, 9), (1, 9), (2, 5), (4, 7), (5, 3), (8, 7), (9, 2)]

private theorem rel : (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u) := by
  unfold R
  decide +kernel

private theorem distance_diagonal : ∀ u, distances u u = 0 := by
  decide +kernel

private theorem distance_bound : ∀ u v, distances u v ≤ 10 := by
  decide +kernel

private theorem distance_step : ∀ w u v, R u v → distances w u < 10 →
      distances w v < 10 ∧ distances w v ≤ distances w u + 1 := by
  unfold R
  decide +kernel

private theorem distance_predecessor : ∀ w v, w ≠ v → distances w v < 10 →
      ∃ u, R u v ∧ distances w u + 1 = distances w v := by
  unfold R
  decide +kernel

private theorem resolving_upper : ∀ u v, u ≠ v → ∃ w ∈ resolving, distances w u < distances w v := by
  decide +kernel

private theorem obligations_distinct : ∀ i, (obligations i).1 ≠ (obligations i).2 := by
  decide +kernel

private theorem obligations_disjoint : ∀ i j, i ≠ j → ∀ w : Fin 10,
    distances w (obligations i).1 < distances w (obligations i).2 →
      ¬ distances w (obligations j).1 < distances w (obligations j).2 := by
  decide +kernel

theorem realized : ∃ R : Fin 10 → Fin 10 → Prop,
    ((∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)) ∧
    sInf {m : ℕ | ∃ S : Finset (Fin 10), solidResolves (solidDist R) (S : Set (Fin 10)) ∧
      S.card = m} = 7 := by
  exact ⟨R, rel, solid_exact_of_certificate R distances
    (solidDist_table (by decide) R distances distance_diagonal distance_step distance_predecessor)
    distance_bound resolving (by decide) resolving_upper obligations obligations_distinct obligations_disjoint⟩

end Solid10x7

namespace Solid10x8

private def R := solidArc 10 ![1022, 1020, 1016, 1008, 128, 784, 176, 544, 720, 80]

private def distances : Fin 10 → Fin 10 → ℕ :=
  ![![0, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![10, 0, 1, 1, 1, 1, 1, 1, 1, 1], ![10, 10, 0, 1, 1, 1, 1, 1, 1, 1], ![10, 10, 10, 0, 1, 1, 1, 1, 1, 1], ![10, 10, 10, 10, 0, 2, 3, 1, 3, 2], ![10, 10, 10, 10, 1, 0, 2, 2, 1, 1], ![10, 10, 10, 10, 1, 1, 0, 1, 2, 2], ![10, 10, 10, 10, 2, 1, 2, 0, 2, 1], ![10, 10, 10, 10, 1, 2, 1, 1, 0, 1], ![10, 10, 10, 10, 1, 2, 1, 2, 3, 0]]

private def resolving : Finset (Fin 10) := {0, 1, 2, 3, 5, 6, 7, 8}

private def obligations : Fin 8 → Fin 10 × Fin 10 :=
  ![(0, 9), (1, 9), (2, 9), (3, 9), (5, 7), (6, 9), (7, 4), (8, 9)]

private theorem rel : (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u) := by
  unfold R
  decide +kernel

private theorem distance_diagonal : ∀ u, distances u u = 0 := by
  decide +kernel

private theorem distance_bound : ∀ u v, distances u v ≤ 10 := by
  decide +kernel

private theorem distance_step : ∀ w u v, R u v → distances w u < 10 →
      distances w v < 10 ∧ distances w v ≤ distances w u + 1 := by
  unfold R
  decide +kernel

private theorem distance_predecessor : ∀ w v, w ≠ v → distances w v < 10 →
      ∃ u, R u v ∧ distances w u + 1 = distances w v := by
  unfold R
  decide +kernel

private theorem resolving_upper : ∀ u v, u ≠ v → ∃ w ∈ resolving, distances w u < distances w v := by
  decide +kernel

private theorem obligations_distinct : ∀ i, (obligations i).1 ≠ (obligations i).2 := by
  decide +kernel

private theorem obligations_disjoint : ∀ i j, i ≠ j → ∀ w : Fin 10,
    distances w (obligations i).1 < distances w (obligations i).2 →
      ¬ distances w (obligations j).1 < distances w (obligations j).2 := by
  decide +kernel

theorem realized : ∃ R : Fin 10 → Fin 10 → Prop,
    ((∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)) ∧
    sInf {m : ℕ | ∃ S : Finset (Fin 10), solidResolves (solidDist R) (S : Set (Fin 10)) ∧
      S.card = m} = 8 := by
  exact ⟨R, rel, solid_exact_of_certificate R distances
    (solidDist_table (by decide) R distances distance_diagonal distance_step distance_predecessor)
    distance_bound resolving (by decide) resolving_upper obligations obligations_distinct obligations_disjoint⟩

end Solid10x8

namespace Solid10x9

private def R := solidArc 10 ![1022, 1020, 1016, 1008, 96, 256, 800, 624, 144, 304]

private def distances : Fin 10 → Fin 10 → ℕ :=
  ![![0, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![10, 0, 1, 1, 1, 1, 1, 1, 1, 1], ![10, 10, 0, 1, 1, 1, 1, 1, 1, 1], ![10, 10, 10, 0, 1, 1, 1, 1, 1, 1], ![10, 10, 10, 10, 0, 1, 1, 3, 2, 2], ![10, 10, 10, 10, 2, 0, 3, 2, 1, 3], ![10, 10, 10, 10, 2, 1, 0, 2, 1, 1], ![10, 10, 10, 10, 1, 1, 1, 0, 2, 1], ![10, 10, 10, 10, 1, 2, 2, 1, 0, 2], ![10, 10, 10, 10, 1, 1, 2, 2, 1, 0]]

private def resolving : Finset (Fin 10) := {0, 1, 2, 3, 4, 6, 7, 8, 9}

private def obligations : Fin 9 → Fin 10 × Fin 10 :=
  ![(0, 9), (1, 9), (2, 9), (3, 9), (5, 9), (6, 5), (7, 8), (8, 5), (9, 6)]

private theorem rel : (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u) := by
  unfold R
  decide +kernel

private theorem distance_diagonal : ∀ u, distances u u = 0 := by
  decide +kernel

private theorem distance_bound : ∀ u v, distances u v ≤ 10 := by
  decide +kernel

private theorem distance_step : ∀ w u v, R u v → distances w u < 10 →
      distances w v < 10 ∧ distances w v ≤ distances w u + 1 := by
  unfold R
  decide +kernel

private theorem distance_predecessor : ∀ w v, w ≠ v → distances w v < 10 →
      ∃ u, R u v ∧ distances w u + 1 = distances w v := by
  unfold R
  decide +kernel

private theorem resolving_upper : ∀ u v, u ≠ v → ∃ w ∈ resolving, distances w u < distances w v := by
  decide +kernel

private theorem obligations_distinct : ∀ i, (obligations i).1 ≠ (obligations i).2 := by
  decide +kernel

private theorem obligations_disjoint : ∀ i j, i ≠ j → ∀ w : Fin 10,
    distances w (obligations i).1 < distances w (obligations i).2 →
      ¬ distances w (obligations j).1 < distances w (obligations j).2 := by
  decide +kernel

theorem realized : ∃ R : Fin 10 → Fin 10 → Prop,
    ((∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)) ∧
    sInf {m : ℕ | ∃ S : Finset (Fin 10), solidResolves (solidDist R) (S : Set (Fin 10)) ∧
      S.card = m} = 9 := by
  exact ⟨R, rel, solid_exact_of_certificate R distances
    (solidDist_table (by decide) R distances distance_diagonal distance_step distance_predecessor)
    distance_bound resolving (by decide) resolving_upper obligations obligations_distinct obligations_disjoint⟩

end Solid10x9

namespace Solid10x10

private def R := solidArc 10 ![1022, 1020, 1016, 1008, 544, 448, 784, 848, 528, 32]

private def distances : Fin 10 → Fin 10 → ℕ :=
  ![![0, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![10, 0, 1, 1, 1, 1, 1, 1, 1, 1], ![10, 10, 0, 1, 1, 1, 1, 1, 1, 1], ![10, 10, 10, 0, 1, 1, 1, 1, 1, 1], ![10, 10, 10, 10, 0, 1, 2, 2, 2, 1], ![10, 10, 10, 10, 2, 0, 1, 1, 1, 2], ![10, 10, 10, 10, 1, 2, 0, 3, 1, 1], ![10, 10, 10, 10, 1, 2, 1, 0, 1, 1], ![10, 10, 10, 10, 1, 2, 3, 3, 0, 1], ![10, 10, 10, 10, 3, 1, 2, 2, 2, 0]]

private def resolving : Finset (Fin 10) := {0, 1, 2, 3, 4, 5, 6, 7, 8, 9}

private def obligations : Fin 10 → Fin 10 × Fin 10 :=
  ![(0, 9), (1, 9), (2, 9), (3, 9), (4, 9), (5, 9), (6, 8), (7, 8), (8, 6), (9, 4)]

private theorem rel : (∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u) := by
  unfold R
  decide +kernel

private theorem distance_diagonal : ∀ u, distances u u = 0 := by
  decide +kernel

private theorem distance_bound : ∀ u v, distances u v ≤ 10 := by
  decide +kernel

private theorem distance_step : ∀ w u v, R u v → distances w u < 10 →
      distances w v < 10 ∧ distances w v ≤ distances w u + 1 := by
  unfold R
  decide +kernel

private theorem distance_predecessor : ∀ w v, w ≠ v → distances w v < 10 →
      ∃ u, R u v ∧ distances w u + 1 = distances w v := by
  unfold R
  decide +kernel

private theorem resolving_upper : ∀ u v, u ≠ v → ∃ w ∈ resolving, distances w u < distances w v := by
  decide +kernel

private theorem obligations_distinct : ∀ i, (obligations i).1 ≠ (obligations i).2 := by
  decide +kernel

private theorem obligations_disjoint : ∀ i j, i ≠ j → ∀ w : Fin 10,
    distances w (obligations i).1 < distances w (obligations i).2 →
      ¬ distances w (obligations j).1 < distances w (obligations j).2 := by
  decide +kernel

theorem realized : ∃ R : Fin 10 → Fin 10 → Prop,
    ((∀ v, ¬ R v v) ∧ ∀ u v, u ≠ v → Xor (R u v) (R v u)) ∧
    sInf {m : ℕ | ∃ S : Finset (Fin 10), solidResolves (solidDist R) (S : Set (Fin 10)) ∧
      S.card = m} = 10 := by
  exact ⟨R, rel, solid_exact_of_certificate R distances
    (solidDist_table (by decide) R distances distance_diagonal distance_step distance_predecessor)
    distance_bound resolving (by decide) resolving_upper obligations obligations_distinct obligations_disjoint⟩

end Solid10x10
