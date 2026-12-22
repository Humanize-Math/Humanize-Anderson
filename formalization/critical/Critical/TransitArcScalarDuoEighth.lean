import Critical.TransitArcScalarOrdinaryEight
import Critical.TransitArcSourceWindow

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcDuoEighthInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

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


open Tangent.Origin Tangent.Radii
variable {g : Gauge W φ m B M}

open Tangent
local notation "Bloc" => Tangent.Match.Velocity Lifts.MatrixData

namespace Room

variable (h : g.Room (-M,x,0)) (hw : ∀ᶠ u in 𝓝 (-M,x,(0:State)), g.Room u)



open Cubic.Warm
local notation "Input" => ℝ × State × State
local notation "Op" => UnitTorusOperator
variable {rates : Contact.Rates} {tail : TailRange}

def DuoEighth (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R D c N : ℝ) : Prop :=
  ∀ {M θ : ℝ} {g : Gauge W φ m B M} {x : State} {u : ℝ},
    Fit N M θ → MeanPath.Interior (g.sample x) P R u → Trajectory.Body.Safe β J M x →
    ∀ (h : g.Room (-M,x,0)) {j : ℕ} (hj : j < g.grid.k)
      {y : ℝ} (hy : y ∈ g.grid.arc j), -M ≤ y → y < -β*M →
    ∀ {η f d : ℝ}, 0 ≤ η → f ≤ c → D ≤ d →
    ∀ (U : (ℕ → Ω) → Op) (a : ℝ) (v : Input) (p : Ends),
      let X := (h.adjustedForm U a hj.le hy v (Cubic.Warm.sample p)).value
      Cubic.Warm.MixedWindow W X 8 p N η f d (radiusTime y)
        (Cubic.Warm.reach N*(1/Real.sqrt N)/(radiusTime y)^3)

theorem duo_eighth (hc : PeelControl W φ q m 2 B J rates tail) (hz : tail.z ≤ 1)
    (b : Family m) (hr : 5*R ≤ rates.height φ β J) :
    ∃ D c : ℝ, 1 ≤ D ∧ 0 < c ∧ ∀ᶠ N in atTop, DuoEighth W φ m B J R D c N := by
  obtain ⟨D,c,hD,hc',ho⟩ := ordinary_eight hc hz b.moving b.profiles
  refine ⟨D,c,hD,hc',?_⟩
  filter_upwards [ho] with N he M θ g x u p hi hx h j hj y hy hl hu η f d hη hf hd U a v z
  have hh : ∃ t : Gauge W φ m B (- -M), t.sample x = g.sample x := by
    rw [neg_neg]
    exact ⟨g,rfl⟩
  obtain ⟨t,ht⟩ := hh
  have hpre : PointCut.BeforeRecord W φ m B J rates (t.sample x) j := by
    rw [ht]
    have hj' : j < (g.sample x).r.k := hj.trans_eq (g.mesh_indices x).1
    refine ⟨g.valid hx,fun l h₀ => hi.trusted l (h₀.trans hj'),?_⟩
    intro l h₀ z hz
    exact (hi.bound l (h₀.trans hj').le z hz).trans_le
      (mul_le_mul_of_nonneg_right hr (g.sample x).i.variance_pos.le)
  have hs : (t.sample x).r.logPoint 0 ≤ y-Real.log 2/2 := by
    rw [ht,Mesh.logPoint,Nat.zero_min]
    have hb := Real.log_le_log (Real.sqrt_pos.mpr (g.grid.pos 0)) g.initial_radius
    rw [Real.log_div (Real.exp_pos _).ne' (by norm_num : (2:ℝ) ≠ 0),Real.log_exp] at hb
    exact hb.trans (sub_le_sub hl (half_le_self (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))))
  have hε : h.data.i.ε^2 ≤ radiusTime y := by
    have e₀ : h.data.i.ε = Real.exp (- - -M) := record_scale h.pos x
    rw [e₀,neg_neg]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr hl) _
  have hn := zero_lt_one.trans p.positive
  have hg : 1 ≤ 1/Real.sqrt N * Real.sqrt (- -M) := by
    rw [neg_neg,div_mul_eq_mul_div,one_mul]
    exact (le_div_iff₀ (Real.sqrt_pos.mpr hn)).mpr (by rw [one_mul];exact Real.sqrt_le_sqrt p.low)
  exact (he h t p.low (neg_neg M).symm.le ((neg_neg M).trans_le p.high)
    (congrArg (fun z : ℝ => ⌊z⌋₊) (neg_neg M)) hj hpre hy
    (by change y < -β*(- -M);rwa [neg_neg]) hs hε hη hf hd (by positivity) hg U a v z).1

end Room
end Gauge
end Critical.Shield.Method.Vary
