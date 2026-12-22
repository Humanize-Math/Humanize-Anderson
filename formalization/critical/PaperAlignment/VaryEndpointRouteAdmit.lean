import PaperAlignment.VaryEndpointRouteStamp

/-! Positive diagonal observations at the terminal law force actual
quarter-step acceptance at every sufficiently large dyadic vertex. -/
noncomputable section
namespace Critical.Shield.Method.Vary.MatrixStart
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance varyEndpointRouteAdmitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {N K B J : ℝ}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath Shooting

open Trajectory (Rules)
open Reset (IncomingFacts)
variable {f : VaryEndpoint.Frame} {b : MassBox φ}
  {A H R : ℝ} {k n : ℕ} {r : Rules}


variable {α T : ℝ} {ι : Type*} {l : Filter ι} {x : ι → VaryEndpoint.Frame} {u : ℝ}
  {w : PAM4D.Grid 4 → ℂ} {ε : ℝ}


open Trajectory (Chart)
open Trajectory.Chart
variable {v : Chart} {d : LocalPlan (v.rate/2)} {s : Plan d.s.β} {m : Method s.setup}
  {j : ℕ} {z : ℝ}
namespace Walk
variable (p : Walk W m B f b k)

variable {p} {rates : Contact.Rates} {C : ℝ}

def ActiveTest (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) {β : ℝ} {q : Plan β} (m : Method q.setup)
    (B : ℝ) (rates : Contact.Rates) (w : PAM4D.Grid 4 → ℂ) (ε : ℝ) : Prop :=
  ∀ᶠ N in atTop, ∀ p : Record.Point N 2,
    |p.i.y*Real.sqrt p.G.det/p.i.length - 1| ≤ 2*(β/2/2)/1000 →
    matrixCube p.G (1/Real.sqrt p.i.length) →
    ε ≤ probeTest (p.law φ (Seed.copy W 0)) MatrixProbe.diag w →
    |p.c-1| < (Outer.threshold φ+1)*p.g^2/p.i.ε^2 ∧
      ActivePoint φ W q.half.half m.half.half B (Outer.threshold φ+1) rates p

theorem route_active (v : Chart) (d : LocalPlan (v.rate/2)) {s : Plan d.s.β}
    {m : Method s.setup} (hα : 0 < α) (C : ℝ) (hw : FourierForm.Bounded w)
    (hε : 0 < ε) (hactive : ActiveTest W φ m B rates w (ε/2)) :
    ∀ᶠ j in atTop, ∀ {f : VaryEndpoint.Frame} {b : MassBox φ} {k : ℕ}
      (p : Walk W m B f b k) (z : ℝ),
      ε ≤ probeTest (f.law φ W z) MatrixProbe.diag w →
      v.ShortClock (v.point j (p.routeStamp v d z j)) →
      dist (lawHomeo.symm (f.law φ W z)) (coarse φ W j (p.routeStamp v d z j)) ≤
        C*Real.exp (-α*scale j) →
      ActivePoint φ W s.half.half m.half.half B (Outer.threshold φ+1) rates
        (p.routePoint z j) := by
  obtain ⟨g,hg⟩ := MatrixProbe.diag_linear hw
  have hg' : 0 ≤ Trajectory.probeScale g := zero_le_one.trans (le_max_left _ _)
  have he := ((scale_exp_tendsto hα).const_mul C).const_mul (Trajectory.probeScale g)
  rw [mul_zero,mul_zero] at he
  have ht : Tendsto (fun N : ℝ => 1/Real.sqrt N) atTop (𝓝 0) := by
    simpa only [Pi.inv_apply,Real.sqrt_inv,Real.sqrt_zero,one_div,id] using
      (show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id).inv_tendsto_atTop.sqrt
  filter_upwards [scale_tendsto.eventually hactive,he.eventually (ge_mem_nhds (half_pos hε)),
    (ht.comp scale_tendsto).eventually (ge_mem_nhds
      (show 0 < 2*(d.s.β/2/2)/1000 by have := s.beta; positivity))] with j hj hcost hprice
  intro f b k p z htest hshort hdist
  let a := p.routeStamp v d z j
  have ha := p.routeStamp_point (v:=v) (d:=d) z j
  rw [← ha]
  have h₀ : |(a.point j 2 (by norm_num)).i.y*Real.sqrt (a.point j 2 (by norm_num)).G.det /
       (a.point j 2 (by norm_num)).i.length-1| ≤ 2*(d.s.β/2/2)/1000 := by
    rw [(a.point j 2 (by norm_num)).size.length]
    exact hshort.2.trans hprice
  have h₁ : matrixCube (a.point j 2 (by norm_num)).G
      (1/Real.sqrt (a.point j 2 (by norm_num)).i.length) := by
    rw [(a.point j 2 (by norm_num)).size.length]
    exact hshort.1
  refine (hj _ h₀ h₁ ?_).2
  have hh := (Trajectory.detector_law (q:=MatrixProbe.diag) (w:=w) g hg
    (lawHomeo.symm (f.law φ W z)) (coarse φ W j a)).trans
      ((mul_le_mul_of_nonneg_left hdist hg').trans hcost)
  rw [coarse,lawHomeo.apply_symm_apply,lawHomeo.apply_symm_apply] at hh
  rw [copied_law]
  linarith only [htest,(abs_le.mp hh).2]

end Walk
end Critical.Shield.Method.Vary.MatrixStart
