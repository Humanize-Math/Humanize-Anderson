import PaperAlignment.ShapeSolveEnds
import Critical.TangentFlowExponent
import Critical.TangentFlowSmall
noncomputable section
namespace Critical.Shape
open PAM4D FixedMass MeasureTheory Filter Topology Set VaryEndpoint Modes
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 630000


namespace Sweep
open Trajectory
local instance solveTangentFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open Tangent Tangent.Radii Gauge.Shot ShapeGauges
open Lifts (MatrixData)
local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "Op" => UnitTorusOperator
variable {τ α H : ℝ} {w : Place}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
variable [StandardBorelSpace Ω] [Nonempty Ω]
open Gauge MeanPath Alarm
variable {J R M : ℝ} {h : w.1 ∈ Icc (0:ℝ) 1}

theorem solve_tangent (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hD : 0 < D) (family : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hu : β ≤ 1/100000000) (hgauges : ∀ᶠ L in atTop, Nonempty (ShapeGauges W φ ψ m D L))
    (hJ : 0 < J) :
    ∀ᶠ R in atTop, ∀ {C K τ M c M' : ℝ},
      1 ≤ C → Reading.charge ≤ C → 0 ≤ K → 0 < τ → τ ≤ 1/100000000 → 0 < M → 0 < c →
      InitialRows W φ ψ m D J C K τ M → ShapeGauges.Schedule W φ ψ m .moved D J R C K τ M 0 0 →
      ShapeGauges.Schedule W φ ψ m .drift D J R C K τ M 0 0 →
      ShapeGauges.Schedule W φ ψ m .jump D J R C K τ M 0 0 →
      ShapeGauges.Schedule W φ ψ m .rows D J R C K τ M c M' →
      ∀ᶠ L in atTop, ∀ {F : ShapeGauges W φ ψ m D L} {w : Place} {h : w.1 ∈ Icc (0:ℝ) 1},
        screened F J R w h → (F.pinned ⟨w.1,h⟩).FreeLevel w.2 → tangent F C K w h hu := by
  filter_upwards [segment_measured W φ ψ m hD family hT hh hδ hu hgauges,
    Board.segment_pulses W φ ψ m hD family hT hh hδ hu hgauges]
      with R hm hp C K τ M c M' hC hd hK hτ huτ hM hc hentry hmoved hdrift hjump hrows
  obtain ⟨c',D',_,_,hmeas⟩ := hm hJ (M' := M') hc
  have ht : τ ≤ 1/400000 := by linarith only [huτ]
  have he : ∀ᶠ L : ℝ in atTop, 10*R ≤ Cubic.allowanceScale L :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/400000)).eventually (eventually_ge_atTop _)
  have hpt : ∀ᶠ L : ℝ in atTop, Board.PointRoom L :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/10)).eventually (eventually_ge_atTop (24*Reading.charge))
  unfold InitialRows at hentry
  unfold ShapeGauges.Schedule at hmoved hdrift hjump hrows
  filter_upwards [tangent_at_board W φ ψ m D hu,hmeas,hp hJ,hentry,hmoved,hdrift,hjump,hrows,
    Tangent.Radii.regime (zero_le_one.trans hC) hτ
      (by linarith only [ht]), Tangent.Radii.fits hτ (by linarith only [ht]),
    Tangent.Radii.prepared hτ hM, Cubic.largeScale, Cubic.afford,he,hpt,
    eventually_ge_atTop (Match.ShapeSolve.price C K), Real.tendsto_exp_atTop.eventually
      (eventually_ge_atTop K)] with L hdir hmeasure hpulse hstart hmv hdft hjp hrw hr hfit hgrid
        hl ha he' hpt' hprice hke F w h hs hf
  let s := F.pinned ⟨w.1,h⟩
  have f : Fit L L τ := hfit le_rfl (by linarith only [s.pos])
  let d : Board s (input L w) L τ M :=
    Board.create f hu hf.around (hgrid f) MeasurableSet.univ
  have hgood : d.good = d.room.self_of_nhds.safe (F.grid.firstFace (-Critical.Budget.a*L)) := by
    have hg := Board.create_good_of_monotone f hu hf.around (hgrid f) MeasurableSet.univ
      (fun _ hi => d.level_le le_rfl hi hr)
    have hlog : Real.log (Tangent.Radii.radius L L τ (Tangent.Radii.count L L τ)) =
        -Critical.Budget.a*L := by
      rw [Tangent.Radii.radius,if_neg (lt_irrefl _),Real.log_exp]
      unfold Critical.Budget.a
      ring
    rw [Set.inter_univ] at hg
    refine hg.trans ?_
    change d.room.self_of_nhds.safe (F.grid.firstFace
      (Real.log (Tangent.Radii.radius L L τ (Tangent.Radii.count L L τ)))) = _
    rw [hlog]
  obtain ⟨hg,hgu,hq⟩ := hs.coupling hr
  have hplate := hs.plate hJ
  have hv := hs.through hu
  have hP : d.Pulses := hpulse h d hplate (by change - -L ≤ 2*L; linarith only [s.pos]) hv
  obtain ⟨hact,hrare⟩ := d.first_probe hf hP
  obtain ⟨hx,hconv⟩ := hmeasure d hplate hv huτ
  obtain ⟨he₀,hp₀⟩ := hstart d hr hg hq hplate hact hrare
  have hv' : MeanPath.Through (s.rolling L w.2) P (-L/100) (2*R) := by
    rwa [neg_neg] at hv
  exact hdir d hx family.moving hplate he' hv hl ha ht hpt' hC hd hK hke hprice hf hconv
    hr hg hgu hq he₀ hp₀ ⟨hmv d hr hg hq hs.1 hf hs.2.1 hplate hv' hP hgood,
      hdft d hr hg hq hs.1 hf hs.2.1 hplate hv' hP hgood,
      hjp d hr hg hq hs.1 hf hs.2.1 hplate hv' hP hgood,
      hrw d hr hg hq hs.1 hf hs.2.1 hplate hv' hP hgood⟩

#print axioms solve_tangent
end Sweep
end Critical.Shape
end
