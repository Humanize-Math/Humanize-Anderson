import Critical.TransitArcScalarTail

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcScalarColumnInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance arcScalarColumnTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 980000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge



local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {v : Input} {σ ρ κ τ : ℝ}




open Outer.Residual
variable {E : Set (ℕ → Ω)} {x x' : UnitTorus} {f : H}



open scoped ComplexConjugate
open Room
open Shot Outer



def ScalarColumns (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J N : ℝ) (hu : β ≤ 1/100000000) : Prop :=
  ∀ {A θ : ℝ} {s : Gauge W φ m B A} {w : Input} {C : ℝ}
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (p : Fit N A θ),
    w ∈ Plate β J A → BaseWindow φ β J N → Tangent.Origin.Window φ J C N →
    0 < w.2.1.2.1 → w.2.1.2.1^2*N ≤ 64 →
    let h := hw.self_of_nhds
    let j := s.grid.firstFace (Real.log (Tangent.Radii.radius N A θ 0))
    h.Activation j (Real.exp (-β*A)) → (ν₀).real (h.safe j)ᶜ ≤ Real.exp (-100*A) →
    let σ := Tangent.Radii.radius N A θ 0
    let r := s.scheduled p hu (Nat.zero_le _)
    let T := r.varianceRow h hw σ
    let g := w.2.1.2.1
    let R₀ := g/1000/root N^5
    |(∫ z, (r.centeredMode h z)^2 ∂ν₀)-g^2| ≤ 3*g*R₀ ∧
    |T (0,1,0,0)| ≤ 24*g^2 ∧ |T (0,0,g,0)-g| ≤ 7*R₀ ∧
    ∀ u, |T (0,0,0,u)| ≤ 68*g*R₀*‖u‖

theorem scalar_columns (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hprof : m.Profiles)
    (B J : ℝ) (hu : β ≤ 1/100000000) :
    ∀ᶠ N in atTop, ScalarColumns W φ m B J N hu := by
  obtain ⟨A₀,h₀⟩ := eventually_atTop.mp
    (Room.three_costs W φ m hprof B (2*|J|) (by positivity))
  obtain ⟨A₁,h₀'⟩ := eventually_atTop.mp
    (Room.slope_costs W φ m hprof B (2*|J|) (by positivity))
  filter_upwards [eventually_ge_atTop A₁,eventually_ge_atTop A₀,grows.eventually (eventually_ge_atTop (100000:ℝ)),
    grows.eventually (eventually_ge_atTop (Real.exp 1 ^ 2)),
    grows.eventually (eventually_ge_atTop (2*|J|)),
    grows.eventually (eventually_ge_atTop (Room.liftFactor q B)),
    read_cost W φ m hprof B J hu,
    velocity_columns W φ m hprof B J hu,short_exp (b:=1) zero_lt_one,
    eventually_ge_atTop |fixedPrice q B|,eventually_ge_atTop B]
    with N hn' hn hx hx' hj hf hread hvel hshort hp₀ hb
  intro A θ s w C hw p hp hv hw₀ hgg hq h j ha hE σ r T g R₀
  let v := h.contact r.bound r.arc
  let ℓ := stretch N A θ (-w.1)
  have hs : 0 < σ := p.pos (Nat.zero_le _)
  have ht : v.S = σ^2 := by
    change Real.exp (-(-Real.log σ))^2 = _
    rw [neg_neg,Real.exp_log hs]
  have hi : j < s.grid.k := Shot.initial_index p hu s
  obtain ⟨hg,hg',-⟩ := h.plate_strength hp p
  obtain ⟨hl,hh,-⟩ := h.plate_physical hp p (by linarith only [hx]) hx' hj hf ht
  have hm : |h.data.c-1| ≤ 2*|J| * h.data.g^2/h.data.i.ε^2 := by
    rw [Room.data,(values h.pos w.2.1 h.inside).1,(values h.pos w.2.1 h.inside).2.1,record_scale]
    exact hp.2.2.bound.le.trans (by gcongr; exact le_abs_self _)
  have he := h₀ A (hn.trans p.low) h hp.1 hg hg' hi r.arc ha hm hl hh p.positive.le p.high
  have he' := h₀' A (hn'.trans p.low) h hp.1 hg hg' hi r.arc ha hm hl hh p.positive.le p.high
  have hi' : h.data.i.ε = Real.exp (-(-w.1)) := record_scale h.pos w.2.1
  have hσ : v.S = (Real.exp (-(-w.1))*ℓ)^2 := by
    rw [ht]
    unfold ℓ stretch
    rw [mul_div_cancel₀ _ (Real.exp_pos _).ne']
  have hc : h.data.g = g := (values h.pos w.2.1 h.inside).2.1
  have hα : amplitudeSq h.data.i v.S h.data.g = (g*ℓ^2)^2 := by
    rw [amplitudeSq,hi',hσ,hc]
    field_simp
    ring
  obtain ⟨h₁,h₂,h₃⟩ := he
  obtain ⟨h₁',h₂'⟩ := he'
  have hP := hread.pilot_rate hp hv hw₀ p hw hgg hq ha
  have hX := hread.pilot hp hv hw₀ p hw hgg hq ha
  have hY := r.mass_cost h hX.size h₁
  have hZ := r.noise_cost h h₂ h₃
  have hA := p.positive.le.trans p.low
  obtain ⟨-,hL⟩ := Plate.limits hp (zero_le_one.trans hA)
  have hε : Real.exp (-(2*A)) ≤ h.data.i.ε := by
    rw [hi']; exact Real.exp_le_exp.mpr (by linarith only [hL,hA])
  have hS : Real.exp (-(4*A)) ≤ v.S := by
    refine le_trans ?_ ((pow_le_pow_left₀ (Real.exp_pos _).le hε 2).trans hl)
    rw [sq,← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  obtain ⟨hY₀,hZ₀⟩ := outside_budget hA hε (hp₀.trans p.low) (hb.trans p.low)
  have hErr : (ν₀).real (h.safe j)ᶜ * Real.exp (10*A)^2 ≤ Real.exp (-A)^2 := by
    refine (mul_le_mul_of_nonneg_right hE (sq_nonneg _)).trans ?_
    rw [sq,sq,← Real.exp_add,← Real.exp_add,← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [hA])
  have hEY := hY.outside (h.safe_meas r.bound)
    (fun z => (r.mass_mode_bound h p ht hl z).trans hY₀) (Real.exp_pos _).le hErr
  have hEZ := hZ.outside (h.safe_meas r.bound)
    (fun z => (r.noise_mode_bound h p ht z).trans hZ₀) (Real.exp_pos _).le hErr
  obtain ⟨hh₀,-⟩ := Plate.origin hp hw₀ hu p hgg hq
  rw [hc] at hg
  obtain ⟨h₆',h₇'⟩ := fifth_budget p hx hh₀ hg hq
  rw [← hα] at h₆'
  obtain ⟨h₆,h₇⟩ := power_budget p hx hh₀ hg hq
  rw [← hα] at h₆
  have h₈ : Real.exp (-A) ≤ root N^(-200:ℤ) := by simpa using (hshort p.low).le
  obtain ⟨-,hf₁,hf₂,hf₃⟩ := hvel hw p hp ha hE
  have h₉ := modeCost.direct (hX.leading.indicator (h.safe_meas r.bound).compl)
    (primary_outside φ (Seed.copy W 0) h.data.i hgg (h.safe_meas r.bound) hE hA)
  have hh' := r.mass_noise_identity h hw ht hX
    (hEY.relax (by linarith only [h₆,h₇,h₈,hgg]))
    (hEZ.relax (by linarith only [h₆,h₇,h₈,hgg]))
    (hf₁.relax (by linarith only [h₇,hgg])) (hf₂.relax (by linarith only [h₇,hgg]))
    (h₉.relax (by linarith only))
  have h₉' := modeCost.direct (hX.leading.indicator (h.safe_meas r.bound).compl)
    (primary_outside_fifth φ (Seed.copy W 0) h.data.i hgg (h.safe_meas r.bound) hE hx
      ((hundred (zero_lt_one.trans p.positive)).le.trans p.low))
  have hr : 0 ≤ g/10000/root N^5 := by
    have hh : 0 < root N := by linarith only [hx]
    positivity
  have hR : R₀ = 10*(g/10000/root N^5) := by unfold R₀; ring
  have hn' := r.noise_accuracy h hw σ hX hP
    (hEZ.relax (by linarith only [h₆',h₇',h₈,hr,hR]))
    (hf₂.relax (by linarith only [h₇',hr,hR])) (h₉'.relax (le_of_eq (by ring)))
  have hc' : ∀ i j, modeCost (Seed.product P) (r.cellMode h i j) R₀ := by
    intro i j
    have hu := (modeCost.complex (h₂' i j)).outside (h.safe_meas r.bound)
      (cell_bound hA hS (h₁' i) (h₁' j)) (Real.exp_pos _).le hErr
    exact hu.relax (by linarith only [h₆',h₇',h₈,hr,hR])
  exact ⟨hX.square_rate hP,hh'.1,hn',r.matrix_accuracy h hw σ hX hc'
    (fun u hu => (hf₃ u hu).relax (by linarith only [h₇',hr,hR]))⟩

end Gauge
end Critical.Shield.Method.Vary
