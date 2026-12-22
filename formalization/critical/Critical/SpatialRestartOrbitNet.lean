import Critical.SpatialRestartOrbitInput
import Critical.SpatialRestartMacroVelocity
import Critical.TangentDuoGrid

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance orbitNetFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

variable {y : ℝ}
local notation "τ" => RealAxis.HeatSymbol.time

open Meter.Trace.Growth

variable {C₀ Z₀ θ₁ : ℝ} {d : GridDrop.Rates β C₀ Z₀ θ₁}

variable {f₀ : ℝ}
variable [StandardBorelSpace Ω] [Nonempty Ω] {κ₁ C₁ α₁ β₀ : ℝ}

attribute [local instance] Room.SpanBundle.meas

variable {H C₂ D₂ E : ℝ}

variable {K₀ A₀ P₀ V₀ : ℝ}


open Tangent Tangent.Origin Tangent.Radii Tangent.Match
open scoped ScoreNoise
local notation "Input" => ℝ × State × State

variable {g : Gauge W φ m B M} {Q : (ℕ → Ω) → UnitTorusOperator}

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem OrbitSite.factor_small (e : g.OrbitSite b r l y N σ J R C L)
    (hf : Fit N M θ) (hj : J ≤ M) (ho : 800 ≤ M) {u g₀ : ℝ} (hu : 0 < u) (hg : 0 < g₀) :
    |Shot.factor M u g₀ (readingVelocity u g₀ (arcDirection b r l (σ • L)))| ≤ 1 := by
  let v := arcDirection b r l (σ • L)
  let X := readingVelocity u g₀ v
  have he : forward u g₀ X = ((0:ℝ),v,(0:State)) := reading_forward hu hg v
  have hm : M ≤ Real.exp M := by linarith only [Real.add_one_le_exp M]
  have hv := jet_speed hf e.mass e.positive e.unit e.slope (hj.trans hm) (ho.trans hm)
  change |Shot.factor M u g₀ X| ≤ 1
  rw [abs_of_pos (Shot.factor_pos _ _ _ _),Shot.factor,he]
  split
  · exact le_rfl
  refine max_le (by change |(0:ℝ)| ≤ 1;rw [abs_zero];exact zero_le_one) ?_
  rw [div_le_iff₀ (Real.exp_pos _),one_mul]
  exact hv.trans ((mul_le_of_le_one_right (Real.exp_pos _).le e.scale_le_one).trans
    (Real.exp_le_exp.mpr (by linarith only [g.pos])))

local notation "S₀" => radiusTime y
local notation "i₀" => g.grid.firstFace y
local notation "U₀" => g.gridPhase (i₀) (b r)
local notation "k₀" => kinetic (b r)

variable {Γ I : Type} [MeasurableSpace Γ] {n : ℕ}

namespace Room
open Tangent.Cylindrical
open Channel
open Tangent.Cylindrical.Local

def RawWindow (s : Gauge W φ m B M) : Prop :=
  1 ≤ M ∧ ∀ {x : State} (h : s.Room (-M,x,0)) (n j : ℕ), j ≤ s.grid.k →
    (motionBudget s:ℝ)*‖h.combined (coord (n+1)) j‖ ≤ (β/2)^2 * Shot.speed m M

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem raw_windows (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ M in atTop, ∀ g : Gauge W φ m B M, RawWindow g := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (4*φ.radius),
    coord_small (W:=W) (B:=B) φ m] with M ha hb h
  intro s
  refine ⟨ha,?_⟩
  intro x r n j hj
  refine h r ?_ _ j hj
  have he : r.data.i.ε = Real.exp (-(-(-M))) := record_scale r.pos x
  rw [he,neg_neg,Real.exp_neg,inv_mul_lt_iff₀ (Real.exp_pos _)]
  linarith only [ha,hb,Real.add_one_le_exp M]

end Room

theorem OrbitSite.net (e : g.OrbitSite b r l y N σ J R C L)
    (w : Room.RawWindow g) (p₀ : g.Shot y) (h : g.Room (-M,b r,0))
    (hr : r ∈ Ioo (0:ℝ) 1) (hs : ∀ t ∈ Icc (0:ℝ) 1, ‖kinetic (b t)‖ ≤ β/1024)
    (ha : ‖a‖ ≤ β/2048) (hd : HasDerivAt (fun t => kinetic (b t)) (σ • L) r)
    (hp : ∀ᵐ z ∂law₀, HasDerivAt (fun u =>
      Meter.reaction (g.gridPhase (i₀) (b u)) (τ (-y)) a z) (Q z) r)
    (d₀ : h.RawMotion n Γ I) (hn : (i₀) ≤ n) (c₀ : ℝ) (hc₀ : |c₀| ≤ 1) :
    let T := Meter.moved (U₀) (τ (-y)) a Q (k₀)
    let d' := d₀.scaled (-c₀) (by rwa [abs_neg])
    let Y := T + Shot.MotionData.charge (U:=d'.response (i₀))
      (Meter.reaction (U₀) (τ (-y)) (k₀))
    (∀ᵐ z ∂(law₀).restrict (h.safe (i₀)), Y z =
      Shot.responseForm (h.contact p₀.bound p₀.arc) z (arcDirection b r l (σ • L))
        (h.correctedJet (d₀.response (i₀)) c₀ (i₀) (0,arcDirection b r l (σ • L),0) z)) ∧
    (∀ ht : 0 < (S₀)/512, Meter.BaseMotion W ht Y (Real.sqrt (S₀)) ((S₀)^2*σ) N ξ C₁ α₁ →
      Nonempty (Room.OrbitBundle g (i₀) (b r) (τ (-y)) (k₀) T N ξ σ C₁ α₁)) := by
  have he := Ioo_subset_Icc_self hr
  have hx := hs _ he
  have hg := (p₀.gap_prefix g e.safe.toInside hx hx).origin
  have hu : ∀ᶠ u in 𝓝 r, u ∈ Icc (0:ℝ) 1 := Icc_mem_nhds hr.1 hr.2
  have h₀ := hu.mono fun u h => (p₀.gap_prefix g (e.regular.domain u h) (hs u h)
    (ha.trans (by linarith only [q.beta]) : ‖a‖ ≤ β/1024)).origin
  have heq : τ (-y) = (S₀) := by rw [RealAxis.HeatSymbol.time,neg_neg]; rfl
  rw [heq] at h₀ hp hg ⊢
  intro T d' Y
  constructor
  · exact h.scaled_form p₀ d₀ c₀ hc₀ e.free.around (e.regular.arc_direction hd) h₀ hp hg
  intro ht hbase
  exact Room.OrbitBundle.of_net (Y:=T) h d' hn p₀.bound w.1 (w.2 h n _ p₀.bound) hbase

end Gauge
end Critical.Shield.Method.Vary

