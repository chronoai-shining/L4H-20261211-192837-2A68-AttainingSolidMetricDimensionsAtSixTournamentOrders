import Target
import SolidOrder6
import SolidOrder7
import SolidOrder8
import SolidOrder9
import SolidOrder10
import SolidOrder11

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hlo hhi
    have hk : k = 4 ∨ k = 5 ∨ k = 6 := by omega
    rcases hk with rfl | rfl | rfl
    · exact Solid6x4.realized
    · exact Solid6x5.realized
    · exact Solid6x6.realized
  · intro k hlo hhi
    have hk : k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases hk with rfl | rfl | rfl
    · exact Solid7x5.realized
    · exact Solid7x6.realized
    · exact Solid7x7.realized
  · intro k hlo hhi
    have hk : k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
    rcases hk with rfl | rfl | rfl | rfl
    · exact Solid8x5.realized
    · exact Solid8x6.realized
    · exact Solid8x7.realized
    · exact Solid8x8.realized
  · intro k hlo hhi
    have hk : k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by omega
    rcases hk with rfl | rfl | rfl | rfl | rfl
    · exact Solid9x5.realized
    · exact Solid9x6.realized
    · exact Solid9x7.realized
    · exact Solid9x8.realized
    · exact Solid9x9.realized
  · intro k hlo hhi
    have hk : k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by omega
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Solid10x5.realized
    · exact Solid10x6.realized
    · exact Solid10x7.realized
    · exact Solid10x8.realized
    · exact Solid10x9.realized
    · exact Solid10x10.realized
  · intro k hlo hhi
    have hk : k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 := by omega
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Solid11x6.realized
    · exact Solid11x7.realized
    · exact Solid11x8.realized
    · exact Solid11x9.realized
    · exact Solid11x10.realized
    · exact Solid11x11.realized
