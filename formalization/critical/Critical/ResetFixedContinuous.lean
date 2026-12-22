import Critical.ResetResponse
import Critical.ResetFixed
import Critical.RadialCompareVector

/-! Continuity for the response with the identity heat symbol. The
kinetic part is anisotropic throughout. It varies strongly on each
fixed graph-domain element. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact Topology
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

variable {D : Set ℝ} {M : ℝ → ℝ} {f : ℝ → Trajectory.Body} {t : ℝ}

theorem Solution.unique {y v : Contact (Space Ω) β}
    (hy : Solution a i t y) (hv : Solution a i t v) : y = v := by
  have he := hy.symbol.trans hv.symbol.symm
  have hb := hy.phase.trans hv.phase.symm
  have ht := neg_injective (hy.time.trans hv.time.symm)
  cases y
  cases v
  cases he
  cases hb
  cases ht
  rfl

private theorem fixed_solve_path (p : VaryMatrix.Path D)
    (a : ℝ → Course (Space Ω) m)
    (hs : ∀ r ∈ D, (a r).a = p.symbol r)
    (hn : ∀ r ∈ D, Screen.Near (a r).a β)
    (hv : ∀ᵐ z ∂supply P, ContinuousOn (fun r => ((a r).pre i).V z) D)
    (hx : ∀ r ∈ D, ∃ y, Solution (a r) i t y) :
    ∃ U : ℝ → Space Ω → UnitTorusL2,
      (∀ r ∈ D, ∀ y, Solution (a r) i t y → U r = y.fixedResponse) ∧
        ∀ᵐ z ∂supply P, ContinuousOn (fun r => U r z) D := by
  classical
  let R (r : ℝ) (z : Space Ω) := if h : r ∈ D then (hx r h).choose.fixedG z else 0
  let V (r : ℝ) (z : Space Ω) := ((a r).pre i).V z + Screen.iso.L (-t)
  have he (r) (hr : r ∈ D) (y) (hy : Solution (a r) i t y) (z) :
      R r z = y.fixedG z := by
    simp only [R,dif_pos hr,(hx r hr).choose_spec.unique hy]
  have hi (r) (hr : r ∈ D) (z) :
      IsDomainInverse ((p.ref r).D + (V r z).toLinearMap.comp UnitTorusDomain.subtype) (R r z) ∧
      ‖R r z‖ ≤ radiusTime t/(β/2) := by
    obtain ⟨y,hy⟩ := hx r hr
    have hg : Screen.Near y.a β := hy.symbol.symm ▸ hn r hr
    have hc : y.b.ref.D = (p.ref r).D := by
      rw [y.principal,hy.symbol,hs r hr]
      exact (matrixKinetic_eq_heat (p.cube r)).symm
    have hd : (p.ref r).D + (V r z).toLinearMap.comp UnitTorusDomain.subtype = y.fixedOp z := by
      ext v : 1
      rw [Contact.fixedOp,RealAxis.HeatSymbol.screened_apply,Sample.apply,hc,hy.phase,
        show y.s = -t by linarith only [hy.time],add_assoc]
      rfl
    have ht : y.S = radiusTime t := by rw [← hy.time]; rfl
    rw [he r hr y hy,hd,← ht]
    exact y.fixed_spec hg q.short z
  let c := ((cutoffGreenSymbol (radiusTime t) 1)⁻¹:ℝ)
  refine ⟨fun r z => (c:ℂ) • R r z e₀,?_,?_⟩
  · intro r hr y hy
    funext z
    have hc : c = y.base⁻¹ := by unfold c; rw [← hy.time]; rfl
    change (c:ℂ) • R r z e₀ = _
    rw [he r hr y hy,hc]
    rfl
  filter_upwards [hv] with z hz
  have hu : ContinuousOn (fun r => V r z) D := hz.add continuousOn_const
  have hh := p.on_vector (R := fun r => R r z) hu
    (fun r hr => (hi r hr z).1) (fun r hr => (hi r hr z).2) e₀
  exact continuousOn_const.smul hh

theorem rolling_near (s : Gauge W φ m B N) {r : ℝ} (hl : N ≤ r)
    (hs : Trajectory.Body.Safe β J r x) (hb : 1/Real.sqrt r ≤ β/256) :
    Screen.Near (s.rolling r x).a β := by
  have he : (s.rollingPoint r x).G = G x := by
    unfold Gauge.rollingPoint
    exact (values _ _ (by rw [max_eq_right hl]; exact hs.toInside)).2.2
  apply matrixHeat_near (matrixCube_of_upper (s.rollingPoint r x).symm
    (s.rollingPoint r x).cube) q.beta
  rw [he]
  exact Trajectory.Body.cube x (hs.small.trans hb)

theorem continuous_fixedResponse (s : Gauge W φ m B N) (hM : ContinuousOn M D)
    (hf : ContinuousOn f D) (hl : ∀ r ∈ D, N ≤ M r)
    (hu : ∀ r ∈ D, M r ≤ (⌊N⌋₊:ℝ)+1)
    (hs : ∀ r ∈ D, Trajectory.Body.Safe β J (M r) (f r))
    (hb : ∀ r ∈ D, 1/Real.sqrt (M r) ≤ β/256)
    (hd : D.Countable) (hi : i ≤ s.grid.k) (ht : t ∈ s.grid.arc i) :
    ∃ U : ℝ → Space Ω → UnitTorusL2,
      (∀ r ∈ D, ∀ y, Solution (s.rolling (M r) (f r)) i t y → U r = y.fixedResponse) ∧
        ∀ᵐ z ∂supply P, ContinuousOn (fun r => U r z) D := by
  exact fixed_solve_path (i := i) (t := t) (P := P)
    (s.path M f hf hl hs) (fun r => s.rolling (M r) (f r)) (fun _ _ => rfl)
    (fun r hr => rolling_near s (hl r hr) (hs r hr) (hb r hr))
    (s.rolling_phases M f hM hf hl hu hs hd hi)
    (fun r hr => rolling_solution s (hs r hr) (hl r hr) (hu r hr) hi ht)

end Critical.Shield.Reset
