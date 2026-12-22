import PaperAlignment.ShapeSweepWidth
import PaperAlignment.ShapeSweepPrepared
import PaperAlignment.ShapeMovedSpatial
import PaperAlignment.ShapeDriftInitial
import Critical.SpatialRestartFourthUnion
import Critical.TangentThermalPrepool

noncomputable section
namespace Critical.Shape
open PAM4D FixedMass MeasureTheory Filter Topology Set VaryEndpoint Modes
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 840000


namespace Sweep
open Trajectory
local instance sweepWideFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ ψ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {L : ℝ} {hL : 0 < L}

variable {base : Frame} {x z : Place} {C e b s : ℝ} {K : ℝ}

open RealAxis Shield Shield.Method Shield.Method.Vary
variable {β N B D : ℝ} {q : Seed.Plan β} {m : Method q.setup}
  {F : ShapeGauges W φ ψ m D L}
local notation "Input" => ℝ × Body × Body
local notation "Coord" => Set.Icc (0:ℝ) 1

variable {ν : Law} {J R H δ u t : ℝ} {i : ℕ → Cutoff}
variable [StandardBorelSpace Ω] [Nonempty Ω]
open ShapeGauges Tangent.Match TwoLoop.Return.FinitePart

open Alarm MeanPath


open Gauge Gauge.Board Alarm.OffBall Alarm.Selection
def jumpDepth (m : Method q.setup) (K : ℝ) : Spatial.Deep.Depth :=
  ⟨256*((256*((frozenExponent q m.H K+400)+16)+1)+3), by
    linarith only [frozenExponent_nonneg m K]⟩

structure Broad (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B K : ℝ) : Prop where
  width : shapeProbeWidth W q B m.H K ≤ m.C
  window : (shapeWindow W φ ψ q.setup.pos B zero_lt_one K
    (show 0 ≤ historyExponent m+112 by linarith only [historyExponent_nonneg m])).choose ≤ m.C
  localized : ∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r 1 K
  base : SegmentClipping W φ ψ 64 B
  high : SegmentClipping W φ ψ ((crudePrice m+2)+10) B
  twice : SegmentClipping W φ ψ (2*(crudePrice m+2)) B
  above : SegmentClipping W φ ψ (128*(crudePrice m+2)) B
  spatial : SegmentClipping W φ ψ (64*(plateDepth (frozenExponent q m.H K)).val) B
  bump : SegmentClipping W φ ψ (64*(Spatial.Deep.bump (plateDepth (frozenExponent q m.H K))).val) B
  motion : SegmentClipping W φ ψ (256*((frozenExponent q m.H K+1)+11)+10) B
  survey : SegmentClipping W φ ψ (256*(((256*((frozenExponent q m.H K+400)+16)+1)+1)+2)) B
  jump : SegmentClipping W φ ψ (64*(jumpDepth m K).val) B
  guard : SegmentClipping W φ ψ (restartPrice m K + 2) (B/2)
  screens : SegmentScreens W φ ψ m 2 B (restartPrice m K + 13)

theorem prepare_wide (φ ψ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (u t : ℝ) (hβ : 0 < β) (hu : β ≤ 1/100000000) :
    ∀ᶠ B in atTop, ∃ (q : Seed.Plan β) (m : Method q.setup) (J δ K : ℝ),
      0 < B ∧ 0 < J ∧ 0 < δ ∧ Nonempty (Family m) ∧ 103 < m.H ∧ β ≤ 10*q.δ ∧ q.δ ≤ β ∧
      Broad W φ ψ m B K ∧
      (∀ᶠ R in atTop, ∀ᶠ L in atTop, ∃ F : ShapeGauges W φ ψ m B L,
        prepared F J R (laws φ W u t) δ) := by
  obtain ⟨w,ε,δ,hw,hw',he,hδ,hr⟩ := probe_neighbourhood φ W u t
  have hT := FixedMass.talenti_sharp_sobolev_four
  obtain ⟨r,v,K,hplan⟩ := Alarm.Selection.segment_make_wide hβ hu W φ ψ hT
  have hc : 0 ≤ crudePrice v+2 := by linarith only [crudePrice_ge v,abs_nonneg v.badRate]
  have hcost : 0 ≤ historyExponent v+112 := by linarith only [historyExponent_nonneg v]
  have hf₀ := frozenExponent_nonneg v K
  have hr₀ := restartPrice_nonneg v K
  have hplate := Spatial.Deep.depth_pos (plateDepth (frozenExponent r v.H K))
  have hb₀ := Spatial.Deep.depth_pos (Spatial.Deep.bump (plateDepth (frozenExponent r v.H K)))
  have hj₀ := Spatial.Deep.depth_pos (jumpDepth v K)
  have ht : Tendsto (fun b : ℝ => b/2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  filter_upwards [ht.eventually (segment_clipping W φ ψ hc),eventually_gt_atTop (0:ℝ),
    segment_probe_interior W φ ψ β,ShapeGauges.supplied W φ ψ,
    ShapeGauges.exists_large (β:=β) W φ ψ,
    segment_clipping W φ ψ (by norm_num : (0:ℝ) ≤ 64),
    segment_clipping W φ ψ (add_nonneg hc (by norm_num : (0:ℝ) ≤ 10)),
    segment_clipping W φ ψ (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hc),
    segment_clipping W φ ψ (mul_nonneg (by norm_num : (0:ℝ) ≤ 128) hc),
    segment_clipping W φ ψ (mul_nonneg (by norm_num : (0:ℝ) ≤ 64) hplate.le),
    segment_clipping W φ ψ (mul_nonneg (by norm_num : (0:ℝ) ≤ 64) hb₀.le),
    segment_clipping W φ ψ (show 0 ≤ 256*((frozenExponent r v.H K+1)+11)+10 by positivity),
    segment_clipping W φ ψ (show 0 ≤ 256*(((256*((frozenExponent r v.H K+400)+16)+1)+1)+2) by positivity),
    segment_clipping W φ ψ (mul_nonneg (by norm_num : (0:ℝ) ≤ 64) hj₀.le),
    ht.eventually (segment_clipping W φ ψ (show 0 ≤ restartPrice v K+2 by positivity))]
    with B hcl hb hin hs hf h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
  let L₁ := shapeProbeWidth W r B v.H K
  let L₂ := (shapeWindow W φ ψ r.setup.pos B zero_lt_one K hcost).choose
  obtain ⟨q,m,hd,hq,⟨d⟩,hh,hready,hprice,ha,hk,hq',hr',hL,hf',hloc,hp⟩ :=
    hplan B hb (max L₁ L₂) (max (crudePrice v + 13) (restartPrice v K + 13))
  have heq : historyExponent m = historyExponent v := by
    rw [historyExponent,historyExponent,ha,hk]
  have hδ' := hq'.trans hr'.symm
  have hyr : restartPrice m K = restartPrice v K := by rw [restartPrice,restartPrice,hf']
  have hW : shapeProbeWidth W q B m.H K ≤ m.C :=
    (shapeProbeWidth_eq (W:=W) (K:=K) (B:=B) hδ' ha hk).trans_le ((le_max_left L₁ L₂).trans hL)
  have hZ {a b θ θ' : ℝ} (h : 0 < a) (h' : 0 < b) (hθ : 0 ≤ θ) (hθ' : 0 ≤ θ')
      (hδ : a = b) (h₀ : θ = θ') :
      (shapeWindow W φ ψ h B zero_lt_one K hθ).choose =
      (shapeWindow W φ ψ h' B zero_lt_one K hθ').choose := by
    subst b θ'
    rfl
  have hb' : Broad W φ ψ m B K := by
    refine ⟨hW,(hZ q.setup.pos r.setup.pos (show 0 ≤ historyExponent m+112 by linarith only [historyExponent_nonneg m]) hcost hδ' (by rw [heq])).trans_le ((le_max_right L₁ L₂).trans hL),
      hloc,h₁,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rwa [hprice]
    · rwa [hprice]
    · rwa [hprice]
    · rwa [hf']
    · rwa [hf']
    · rwa [hf']
    · rwa [hf']
    · change SegmentClipping W φ ψ (64*(256*((256*((frozenExponent q m.H K+400)+16)+1)+3))) B
      rw [hf']
      exact h₉
    · rwa [hyr]
    · rw [hyr]
      exact hp.weaken (le_max_right _ _)
  have hscr : SegmentScreens W φ ψ m 2 B (crudePrice m+13) := by
    rw [hprice]
    exact hp.weaken (le_max_left _ _)
  obtain ⟨J,hJ,hj⟩ := hin d hh hq hd hu hT hready
  have hcore := Gauge.segment_cores d hh hb hq hu hT hscr
  refine ⟨q,m,J,δ,K,hb,hJ,hδ,⟨d⟩,hh,hd,hq,hb',?_⟩
  have hpr : crudePrice m + 2 ≤ crudePrice v + 2 := by rw [hprice]
  filter_upwards [hj] with R hi
  filter_upwards [hi hw hw' he,hs m hready,hf q m hd,Gauge.segment_free_levels hpr hcl hcore J R]
    with L ha hu' ⟨F⟩ hfree
  refine ⟨F,?_⟩
  intro z hz hG hclock hld
  let s := F.pinned ⟨z.1,hz.1⟩
  obtain ⟨hsafe,⟨u₁,hv⟩⟩ := ha hz.1 s z.2 hz.2 hG hclock (hr _ hld)
  exact ⟨⟨hu' hz.1 s,hsafe,u₁,hv⟩,hfree hz.1 s hsafe hv⟩

end Sweep
end Critical.Shape
