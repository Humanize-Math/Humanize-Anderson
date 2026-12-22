import PaperAlignment.ShapeSweepProbe
import PaperAlignment.ShapeAlarmProbe
import PaperAlignment.ShapeScorePlan
import PaperAlignment.ShapeScoreFree
import PaperAlignment.ShapeSupplyFinal

/-! Selection of the finite physical parameters and the open comparison
region, prior to choosing any of the linear-response parameters. -/
noncomputable section
namespace Critical.Shape
open PAM4D FixedMass MeasureTheory Filter Topology Set VaryEndpoint Modes
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 630000


namespace Sweep
open Trajectory
local instance sweepPreparedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {ν : Law} {J R H δ u t : ℝ} {i : ℕ → Cutoff}
variable [StandardBorelSpace Ω] [Nonempty Ω]
open ShapeGauges Tangent.Match TwoLoop.Return.FinitePart

open Alarm MeanPath

def prepared (F : ShapeGauges W φ ψ m D L) (J R : ℝ) (ν : Law) (δ : ℝ) : Prop :=
  ∀ (z : Place) (h : z ∈ domain L), matrixCube z.2.G (1/Real.sqrt L) →
    |z.2.clock/L - 1| ≤ 2*β/1000 →
    Paper.BL.ld ν (stateLaw W (segment φ ψ z.1 h.1) L z.2) ≤ δ →
      screened F J R z h.1 ∧ (F.pinned ⟨z.1,h.1⟩).FreeLevel z.2

theorem prepare (φ ψ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (u t : ℝ) (hβ : 0 < β) (hu : β ≤ 1/100000000) :
    ∀ᶠ B in atTop, ∃ (q : Seed.Plan β) (m : Method q.setup) (J δ : ℝ),
      0 < B ∧ 0 < J ∧ 0 < δ ∧ Nonempty (Family m) ∧ 103 < m.H ∧ β ≤ 10*q.δ ∧ q.δ ≤ β ∧
      m.ReadyBasis (segment φ ψ 0 ⟨le_rfl,zero_le_one⟩) (2+1) B ∧
      (∀ᶠ R in atTop, ∀ᶠ L in atTop, ∃ F : ShapeGauges W φ ψ m B L,
        prepared F J R (laws φ W u t) δ) := by
  obtain ⟨w,ε,δ,hw,hw',he,hδ,hr⟩ := probe_neighbourhood φ W u t
  have hT := FixedMass.talenti_sharp_sobolev_four
  obtain ⟨H,hH,hplan⟩ := Alarm.Selection.segment_make hβ hu W φ ψ hT
  have hc := Seed.segment_rare φ ψ (Seed.copy W 0) (show 0 < H + 1 by linarith)
  have ht : Tendsto (fun b : ℝ => b/2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  filter_upwards [ht.eventually hc,eventually_gt_atTop (0:ℝ),
    segment_probe_interior W φ ψ β,ShapeGauges.supplied W φ ψ,
    ShapeGauges.exists_large (β:=β) W φ ψ] with B hcl hb hin hs hf
  obtain ⟨q,m,hd,hq,⟨d⟩,hh,hready,hprice,hp⟩ := hplan B hb
  obtain ⟨J,hJ,hj⟩ := hin d hh hq hd hu hT hready
  have hcore := Gauge.segment_cores d hh hb hq hu hT hp
  refine ⟨q,m,J,δ,hb,hJ,hδ,⟨d⟩,hh,hd,hq,hready,?_⟩
  filter_upwards [hj] with R hi
  filter_upwards [hi hw hw' he,hs m hready,hf q m hd,Gauge.segment_free_levels hprice hcl hcore J R]
    with L ha hu' ⟨F⟩ hfree
  refine ⟨F,?_⟩
  intro z hz hG hclock hld
  let s := F.pinned ⟨z.1,hz.1⟩
  obtain ⟨hsafe,⟨v,hv⟩⟩ := ha hz.1 s z.2 hz.2 hG hclock (hr _ hld)
  exact ⟨⟨hu' hz.1 s,hsafe,v,hv⟩,hfree hz.1 s hsafe hv⟩

end Sweep
end Critical.Shape
