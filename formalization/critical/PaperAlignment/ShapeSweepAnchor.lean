import PaperAlignment.ShapeSweepRead
import Critical.TransitLevelViewed

/-! Identification of the fixed measurements with the laws along
the affine shape path, including the two endpoints. -/
noncomputable section
namespace Critical.Shape
open PAM4D FixedMass MeasureTheory Filter Topology Set VaryEndpoint Modes
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 630000


namespace Sweep
open Trajectory
local instance sweepAnchorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open TwoLoop.Return.FinitePart MeanPath

theorem state_law (φ ψ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (hL : 0 < L) (base : Frame) (hz : z ∈ domain L) :
    stateLaw W (segment φ ψ z.1 hz.1) L z.2 = (physical hL base).law φ ψ W z := by
  rw [stateLaw,dif_pos hL,Body.exact_record _ _ hz.2,physical_law φ ψ W hL base hz.2]
  let p := z.2.point hL hz.2
  let a := segment φ ψ z.1 hz.1
  let b := mix φ ψ z.1
  apply ProbabilityMeasure.toMeasure_injective
  let g := fun x => kernel16 (p.directInverse x)
  have hg : Measurable g := kernel16_continuous.measurable.comp p.directInverse_measurable
  have he : a.sample W p.i.ε =ᵐ[(P : Measure Ω)] b.sample W p.i.ε :=
    by
      filter_upwards [sample_segment φ ψ p.i.positive hz.1 W,
        sample_mix φ ψ p.i.positive hz.1 W] with ω hx hy
      exact hx.trans hy.symm
  have hh := congrArg (Measure.map g) ((Seed.copy_law W a 0 p.i.positive).trans
    (Measure.map_congr he))
  rw [Measure.map_map hg (a.measurable_sample _ _), Measure.map_map hg (b.measurable_sample _ _)] at hh
  change (p.law a (Seed.copy W 0) : Measure Fourier) = (p.law b W : Measure Fourier)
  rw [← p.original_law a _,← p.original_law b W]
  exact hh

def screened (F : ShapeGauges W φ ψ m D L) (J R : ℝ)
    (z : Place) (hz : z.1 ∈ Icc (0:ℝ) 1) : Prop :=
  let v := F.pinned ⟨z.1,hz⟩
  v.Supplied ∧ Body.Safe β J L z.2 ∧ ∃ u, Interior (v.sample z.2) P R u

theorem measured {J R α ε : ℝ} (hK : IsCompact K) (hk : K ⊆ domain L)
    (hs : ∀ z, ∀ h : z ∈ K, screened F J R z (hk h).1)
    (hA : 1 ≤ L) (hD : 0 ≤ Seed.View.D q)
    (hα : 10*α ≤ Critical.Budget.tau Critical.Budget.a)
    (hr : 20*α ≤ 1) (he : testCost L (Seed.View.D q) α < e)
    (hc : Seed.View.Charges q L L)
    (hε : Freeze.Tolerance (10*q.δ) ε) (hh : 1/Real.sqrt L ≤ ε) :
    Nonempty (TestTable K ((physical hL base).law φ ψ W) (see F) L e) := by
  classical
  let a (z : Place) := if h : z.1 ∈ Icc (0:ℝ) 1 then segment φ ψ z.1 h else φ
  refine table_exists (ψ := a) (V := Seed.copy W 0) hK
    ((physical_continuous φ ψ W hL base).mono hk) hA hD hr he ?_
  intro z hz
  obtain ⟨hp,hx,u,hi⟩ := hs z hz
  let v := F.pinned ⟨z.1,(hk hz).1⟩
  obtain ⟨d,hd,hsize,havg⟩ := v.interior_pinned hp hc hx hi hε hh hα
  rw [show a z = segment φ ψ z.1 (hk hz).1 from dif_pos (hk hz).1]
  refine ⟨d,hd.trans (state_law φ ψ W hL base (hk hz)),hsize,?_⟩
  intro f hf
  rw [see,dif_pos (hk hz).1]
  exact havg f hf

end Sweep
end Critical.Shape
