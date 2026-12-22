import PaperAlignment.SpeedSolve
import Critical.TransitTestedSolve

/-! Retain the speeds of the solution of the terminal linear system
when passing to a single direction on a neighborhood. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance decaySystemFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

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

variable [StandardBorelSpace Ω] [Nonempty Ω] {f : ℕ} {len : ℕ → ℕ} {δ c α : ℝ}

namespace Shooting
local notation "k₀" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0


/-- The measured terminal system, with the original velocity at the
input and the gain at every boundary, including the last one. -/
def Decays (N A θ C g d : ℝ) (T : Readings MatrixData) (v : State) : Prop :=
  let v' := Trajectory.physicalSpeed g v
  let k := Tangent.Radii.count N A θ
  let r := Tangent.Radii.radius N A θ
  ∃ (a b : ℝ) (ρ : State),
    let X := Tangent.Match.trial a b g (1,ρ)
    Matched (T.m 0) (T.b 0) C d N g a b ∧
    v = reverseVelocity (r 0) g X ∧
    T.matrix k X = 0 ∧
    |v'.1| * r 0 ^ 2 ≤ 2*N ∧
    |v'.2.1+d*(g^2)^2| ≤ Tangent.cost C*(g^2)^2*N^(-1/200:ℝ) ∧
    ‖v'.2.2‖ ≤ 184*(1+C)*g^2*N^(-1/200:ℝ) ∧
    ∀ j ≤ k, T.D j X ≤ 4*(1+C)*(g*N^(-1/50:ℝ))*(r 0/r j)^(1/4:ℝ)

variable (h : Regime C N θ) (p : Fit N A θ) (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64)
  (he : |Gauge.leading w.2.1| ≤ C)
  (hf : Matched (T.m 0) (T.b 0) C (Gauge.leading w.2.1) N w.2.1.2.1 a b)
  (hi : T.Initial ((h.geometry p hg hq).budget h.ready) (h.geometry p hg hq).size a b)
  (ht : T.Iteration ((h.geometry p hg hq).budget h.ready) (h.geometry p hg hq).size a b)

include he hf hi ht in

theorem tested_decay (hl : 0 < Gauge.leading w.2.1) (G : Trajectory.DirectionTest) (hC : C ≤ N)
    (hK : 1280 ≤ K) (hd : 0 < δ) (hc : 0 < c) (hδ : δ ≤ 1/400)
    (hk : 184*(1+C)*64 ≤ K) (hr : c ≤ β/240)
    (hctrl : Gauge.StubControl W φ m B J R N f len)
    (htrack : Gauge.EndControl W φ m B J R N C α)
    (hs : ActiveCenter W φ m B J R N n w) (hn : ⌊A⌋₊ = n) (ha : A = max N (n:ℝ))
    (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    {P : s.Shot (-Critical.Budget.a*A)} (d₀ : Gauge.EndBlock P hw.self_of_nhds (r₀))
    (e : Gauge.Bounds) (heq : T.D = (d₀.close (k₀) e).D)
    (htp : ∀ X : Tangent.Match.Velocity MatrixData, X.1 = 1 → ‖direction (reverseVelocity (r₀) w.2.1.2.1 X)‖ ≤ Real.exp (8*A) →
      P.FixedTransport hw.self_of_nhds (d₀.U X))
    (hb : ∀ ρ : State, let x := Tangent.Match.trial a b w.2.1.2.1 (1,ρ)
      T.matrix (k₀) x = 0 →
      Gauge.Board.testedFlight (s:=s) (w:=w) (N:=N) (θ:=θ) G f len n J R C x) :
    let r := Gauge.wideInstrument W φ m B J R hK hd hc C α
    ∃ v ∈ velocities kinetic (moveCost K N δ),
      Decays N A θ C w.2.1.2.1 (Gauge.leading w.2.1) T v ∧ ∀ᶠ u in 𝓝[stateBox n] w,
      v ∈ (((FieldSpeed.guard W φ m B J R C θ G).limitRule (observe W φ m B J R r)).tests N n).good u := by
  intro r
  let z := resolved h p hg hq he hf hi ht
  obtain ⟨ρ,⟨hρ,_,_,_,hq',hkin,_,hD⟩,_⟩ := z.T_decay
  have hh := (resolved_finish h p hg hq he hf hi ht ρ).mp hρ
  have h₀ : z.move ρ ∈ velocities kinetic (moveCost K N δ) :=
    z.admissible (r:=r) ρ hρ hδ hk
  have hv := z.speed_bound ρ hρ hC p.low
  have hvel := z.velocities_hit ρ hρ
  have hb' : ‖kinetic (z.move ρ)‖ ≤ A^2 := by
    change ‖-ρ.2.2‖ ≤ _
    rw [norm_neg]
    apply le_trans _ (one_le_pow₀ (h.ready.large.trans p.low))
    linarith only [z.coordinates ρ hρ,abs_nonneg ρ.1,abs_nonneg ρ.2.1]
  have he' : z.move ρ = reverseVelocity (r₀) w.2.1.2.1
      (Tangent.Match.trial a b w.2.1.2.1 (1,ρ)) := resolved_same h p hg hq he hf hi ht ρ
  have hm := resolved_scalar h p hg hq he hf hi ht ρ hρ
  have hm' : |(z.move ρ).1| * (r₀)^2 ≤ 2*N := by
    change |-(z.forward ρ).1| * _ ≤ _
    rw [abs_neg]; exact hm
  have hc₀ : Decays N A θ C w.2.1.2.1 (Gauge.leading w.2.1) T (z.move ρ) := by
    refine ⟨a,b,ρ,hf,he',hh,?_⟩
    have hu : Trajectory.physicalSpeed w.2.1.2.1 (z.move ρ) = z.forward ρ := (z.signs ρ).symm
    rw [hu]
    exact ⟨hm,hq',hkin,hD⟩
  rw [he'] at hc₀ h₀ hv hvel hb' hm'
  obtain ⟨hh₀,hh₁⟩ := hb ρ hh hvel.1 hvel.2 hv
  have hguard := FieldSpeed.near (W:=W) (φ:=φ) (m:=m) (B:=B) (J:=J) (R:=R)
    ha hg (zero_lt_one.trans_le h.ready.large) hl hvel.1 hvel.2 hm' hh₁
  refine ⟨_,h₀,hc₀,(FieldSpeed.guard W φ m B J R C θ G).together (observe W φ m B J R r) (hh₀.good hctrl hs hn ha hw hv hb' hK hd hc hr ?_) hguard⟩
  refine htrack (k:=k₀) (e:=e) (X:=Tangent.Match.trial a b w.2.1.2.1 (1,ρ))
    hw d₀ hs hn ha rfl hv (htp _ rfl hv) ?_
  have hy : -Critical.Budget.a*A ≤ 0 := by
    unfold Critical.Budget.a
    linarith only [s.pos]
  have hh' := (resolved h p hg hq he hf hi ht).read_bound ρ hρ
    (resolved_read h p hg hq he hf hi ht hy zero_le_one
      (Real.one_le_exp_iff.mpr (by linarith only [s.pos])))
  rw [neg_mul,sub_neg_eq_add,one_mul] at hh'
  rw [← heq]
  exact hh'

end Shooting

end Critical.Shield.Method.Vary
