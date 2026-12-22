import PaperAlignment.ShapeSweepBox
import PaperAlignment.ShapeSweepSensor
import PaperAlignment.ShapeSweepAnchor

/-! Compact confinement. A segment can start at any point in the
accumulated error budget, without restarting the physical cutoff. -/
noncomputable section
namespace Critical.Shape
open PAM4D FixedMass MeasureTheory Filter Topology Set VaryEndpoint Modes
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 630000


namespace Sweep
open Trajectory
local instance sweepGuardFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ ψ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {L : ℝ} {hL : 0 < L}

variable {base : Frame} {x z : Place} {C e b s : ℝ} {K : Set Place}

open RealAxis Shield Shield.Method Shield.Method.Vary
variable {β N B D : ℝ} {q : Seed.Plan β} {m : Method q.setup}
  {F : ShapeGauges W φ ψ m D L}
local notation "Input" => ℝ × Body × Body
local notation "Coord" => Set.Icc (0:ℝ) 1

variable {l r : ℕ} {y w : Place} {ν : Law} {δ : ℝ}

theorem confined (hx : x ∈ domain L)
    (hg : ((physical hL base).f x).G = 1) (hr : l < r) (he : 0 ≤ e) (hC : 0 ≤ C)
    (hy : (physical hL base).ready φ ψ W x C e l r y)
    (hh : Paper.BL.ld ν ((physical hL base).law φ ψ W x) + (r:ℝ)*(3*e) < δ)
    (hw : w ∈ area φ ψ W hL base K y C e (((l+1:ℕ):ℝ)/r))
    (hk : K ⊆ domain L) :
    matrixCube w.2.G (C/L) ∧ |w.2.clock-x.2.clock| ≤ C ∧
      Paper.BL.ld ν ((physical hL base).law φ ψ W w) < δ := by
  let p := physical hL base
  have hp : (0:ℝ) < r := by exact_mod_cast (Nat.zero_le _).trans_lt hr
  have ht : y.1 = (l:ℝ)/r := hy.1
  have hv : w.1 ≤ 1 := hw.2.2.1.trans
    ((div_le_iff₀ hp).mpr (by rw [one_mul]; exact_mod_cast hr))
  have hm := p.move_add hy.2.1 hw.2.2.2.1
  rw [← ht,add_sub_cancel] at hm
  obtain ⟨hd,hG⟩ := (travel_iff hL base hx.2 (hk hw.1).2).mp hm
  rw [frame_eq hL base hx.2] at hg
  change x.2.G = 1 at hg
  rw [hg] at hG
  refine ⟨fun i j => (hG i j).trans (mul_le_of_le_one_right (by positivity) hv),
    hd.trans (mul_le_of_le_one_right hC hv),?_⟩
  refine (Paper.BL.triangle _ (p.law φ ψ W x) _).trans_lt (lt_of_le_of_lt ?_ hh)
  refine add_le_add le_rfl ((Paper.BL.triangle _ (p.law φ ψ W y) _).trans
    ((add_le_add hy.2.2 hw.2.2.2.2).trans ?_))
  have hle : (l:ℝ) + 1 ≤ r := by exact_mod_cast hr
  simpa only [add_mul,one_mul] using mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ 3*e)

theorem ready_box (hx : x ∈ domain L)
    (hg : ((physical hL base).f x).G = 1) (hbase : base.i.length ≠ L)
    (hr : l < r) (he : 0 ≤ e) (hC : 0 ≤ C)
    (hy : (physical hL base).ready φ ψ W x C e l r y)
    (hh : Paper.BL.ld ν ((physical hL base).law φ ψ W x) + (r:ℝ)*(3*e) < δ) :
    y ∈ box φ ψ W hL base C x.2.clock δ ν := by
  obtain ⟨h,hG,hd,ht⟩ := contained hx hg hbase hr he hC hy
  exact ⟨h,fun i j => (hG i j).trans
    (div_le_div_of_nonneg_right (lt_add_one C).le hL.le),hd.trans (lt_add_one C).le,
    (Paper.BL.triangle _ _ _).trans ((add_le_add le_rfl ht).trans hh.le)⟩

end Sweep
end Critical.Shape
