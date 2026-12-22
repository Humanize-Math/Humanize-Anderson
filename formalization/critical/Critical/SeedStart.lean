import Critical.SeedMesh
import Critical.SeedField
import Critical.SeedRare
import Critical.SeedPrincipal

/-! Initial data shared by both physical problems. The probability
estimate is uniform over all strengths in the corridor and all clipping
thresholds above one fixed value. -/
noncomputable section
namespace Critical.Seed
open PAM4D FixedMass MeasureTheory Filter Topology Modes
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

def changed (B : ℝ) (i : Cutoff) : Set (Ω × ℝ) :=
  {x | clampedPotential B i.strength i.ε (Resampling.field φ W i x) ≠
    rawPotential i.strength i.ε (Resampling.field φ W i x)}

theorem threshold : ∃ B₀ : ℝ, 0 < B₀ ∧ ∃ N₀ : ℝ, ∀ B ≥ B₀, ∀ N ≥ N₀, ∀ i : Cutoff,
    N ≤ i.length → i.strength ≤ 2*Real.pi →
    (normalProduct P : Measure (Ω × ℝ)).real (changed φ W B i) ≤ Real.exp (-180*N) := by
  obtain ⟨B₀,h₀,N₀,h⟩ := rare φ W (show (0:ℝ) < 180 by norm_num)
  refine ⟨B₀,h₀,N₀,?_⟩
  intro B hB N hN i hi hs
  have hc : changed φ W B i ⊆ changed φ W B₀ i := by
    intro x hx hxe
    apply hx
    refine (clampedPotential_eq_iff (h₀.le.trans hB) _).mpr ?_
    intro z
    exact ((clampedPotential_eq_iff h₀.le _).mp hxe z).trans
      (div_le_div_of_nonneg_right hB (sq_nonneg _))
  exact (measureReal_mono hc).trans ((h i (hN.trans hi) hs).trans
    (Real.exp_le_exp.mpr (by linarith only [hi])))

variable {β : ℝ}

structure Start (s : Setup β) (L B N : ℝ) (i : Cutoff) : Prop where
  hl : 0 ≤ L
  hb : 0 < B
  low : N ≤ i.length
  high : i.length ≤ 2*N
  good : s.Good N ⌊i.length⌋₊
  bottom : 8*(L+B+1)+2 ≤ N
  offset : 1 + Real.log (8*(L+B+1))/2 ≤ β*N/20
  price : (normalProduct P : Measure (Ω × ℝ)).real (changed φ W B i) ≤ Real.exp (-180*N)

theorem start_large : ∃ B₀ : ℝ, 0 < B₀ ∧ ∀ B ≥ B₀, ∀ (s : Setup β) (L : ℝ), 0 ≤ L →
    ∃ T : ℝ, ∀ N ≥ T, ∀ i : Cutoff, N ≤ i.length → i.length ≤ 2*N →
      i.strength ≤ 2*Real.pi → Start φ W s L B N i := by
  obtain ⟨B₀,h₀,N₀,h⟩ := threshold φ W
  refine ⟨B₀,h₀,?_⟩
  intro B hB s L hL
  obtain ⟨A,hA⟩ := s.good
  let d := 20*(1 + Real.log (8*(L+B+1))/2)
  refine ⟨max (max N₀ A) (max (8*(L+B+1)+2) (d/β)),?_⟩
  intro N hN i hi hu hs
  obtain ⟨ha,hb⟩ := max_le_iff.mp hN
  obtain ⟨hc,hd⟩ := max_le_iff.mp hb
  refine ⟨hL,h₀.trans_le hB,hi,hu,hA _ (max_le_iff.mp ha).2 _ hi,hc,?_,
    h B hB N (max_le_iff.mp ha).1 i hi hs⟩
  have he := (div_le_iff₀ s.beta).mp hd
  unfold d at he
  linarith only [he]

variable {φ W} {s : Setup β} {L B N c : ℝ} {i : Cutoff}
namespace Start
variable (h : Start φ W s L B N i)
include h

theorem grid_exists : Nonempty (Mesh s N (micro L B i)) :=
  mesh s h.hl h.hb h.bottom h.low h.high

theorem clipped (hm : |c-1| ≤ L/i.ε^2) (d : Kinetic) (x : Ω × ℝ) :
    micro L B i * ‖(sample φ W B i c d).V x‖ ≤ 1/8 :=
  (mul_le_mul_of_nonneg_left ((size φ W h.hb i c d x).trans
    (add_le_add hm le_rfl)) (micro_pos h.hl h.hb i).le).trans (micro_bound h.hl h.hb i)

end Start
end Critical.Seed
