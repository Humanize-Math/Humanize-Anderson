import Critical.TransitPadScale
import Critical.TransitPadBoard

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitPadRunFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match



variable {b : ℝ} {a : Plan b} {r : Method a.setup} {t : Gauge W φ r B A}
  {k f l : ℕ} {X : TangentV}
local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "rad" => Tangent.Radii.radius N A θ


/-- The same signed motion chosen on the initial board is transported to every
full observation following the handoff radius. The rate is relative to the
measured charge, apart from an exponentially small additive error. -/
def RunTo (hk : k ≤ endIndex) (X : TangentV)
    (t : Gauge W φ r B A) (R : ℝ) : Prop :=
  ∀ (_ : ∀ᶠ u in 𝓝 w, t.Room u) (h : t.Room w) {j : ℕ} (hj : j+1 < t.grid.k),
    Real.exp (-A/91) ≤ Real.sqrt (t.grid.t (j+1)) →
    t.BeforeShot w (t.grid.logPoint (j+1)) (2*R) → h.Exclusion (j+1) (crudePrice r) →
    (t.full_trial hj).blockNorm h (r₀) X (d.follow h hk X j) ≤
      ENNReal.ofReal (Real.exp (A/8)*d.charge hk X + Real.exp (-A/7))

include d in
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem level_before (hr : Regime C N θ) (hk : k ≤ endIndex) (he : s.PadPrefix t)
    (hu : rad k ≤ Real.exp (-A/90))
    (ht : Real.exp (-A/91) ≤ Real.sqrt (t.grid.t (j+1))) :
    ∀ i < k, level s N θ i < j+1 := by
  intro i hi
  suffices hh : level s N θ k ≤ j from Nat.lt_succ_of_le ((d.level_le hk hi.le hr).trans hh)
  have he' := (d.level_le (le_refl _) hk hr).trans_eq (level_end (s:=s) (N:=N) (θ:=θ))
  by_cases hj : (last) ≤ j
  · exact he'.trans hj
  have hh : j+1 ≤ (last) := Nat.succ_le_of_lt (not_le.mp hj)
  apply s.grid.first_le
  rw [Mesh.logPoint,min_eq_left (hh.trans (s.endShot d.fit d.small).bound),
    he.aligned (s.endShot d.fit d.small) hh]
  exact Real.log_le_log (d.fit.pos hk)
    (hu.trans ((Real.exp_le_exp.mpr (by linarith only [s.pos])).trans ht))

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem norm_ae (p : t.Shot y) (h : t.Room w) (α : ℝ) (X : TangentV)
    {U V : (ℕ → Ω) → UnitTorusOperator} (he : U =ᵐ[ν₀] V) :
    p.blockNorm h α X U = p.blockNorm h α X V := by
  unfold Shot.blockNorm
  apply iSup_congr
  intro z
  apply eLpNorm_congr_ae
  filter_upwards [ae_restrict_of_ae he] with ω hω
  simp only [Shot.blockEntry,Shot.blockRow,Shot.noiseRow,hω]

def Receives (t : Gauge W φ r B A) (A' : ℝ) (f l : ℕ) :=
  ∀ {y : ℝ} (_ : t.Shot y) (_ : -Critical.Budget.a*A' ≤ y) {j : ℕ},
    j+1 < t.grid.firstFace y →
    t.grid.t (t.grid.firstFace y) ≤ A'^(f+2+2*(4*l))*t.grid.t (j+1) →
    Real.exp (-A'/91) ≤ Real.sqrt (t.grid.t (j+1))

theorem early_of_run (hr : Regime C N θ) (hk : k ≤ endIndex) (he : s.PadPrefix t)
    (hu : rad k ≤ Real.exp (-A/90))
    (hd : Real.exp (A/8)*d.charge hk X + Real.exp (-A/7) ≤ Real.exp (-A/9))
    (hx : X.1 = 1) (ht : Receives t A f l)
    (hc : d.RunTo hk X t R) (hw : ∀ᶠ u in 𝓝 w, t.Room u)
    (p : t.Shot y) (hy : -Critical.Budget.a*A ≤ y)
    (hb : t.BeforeShot w y (2*R)) (h : t.Room w)
    (hf : h.Exclusion (t.grid.firstFace y) (crudePrice r)) :
    p.Early h (reverseVelocity (r₀) w.2.1.2.1 X) f l := by
  refine ⟨_,hd,Or.inl ⟨(r₀),X,hx,rfl,add_nonneg
    (mul_nonneg (Real.exp_pos _).le (d.charge_nn _ _)) (Real.exp_pos _).le,?_⟩⟩
  intro pick hp hq
  obtain ⟨Γ,I,hΓ,u,hoff,heq⟩ := d.shift h he p hy hr hk X
  refine ⟨Γ,I,hΓ,u,fun i => (hoff _).mpr
    (d.level_before hr hk he hu (ht p hy (hp i) (hq i).2)),fun i => ?_⟩
  rw [norm_ae _ _ _ _ (heq (pick i))]
  have hh := (t.grid.logPoint_mono (hp i).le).trans p.arc.1
  exact hc hw h ((hp i).trans_le p.bound) (ht p hy (hp i) (hq i).2)
    (fun j hj x hxl hx' => hb j hj x hxl (hx'.trans_le hh))
    (fun j hj => hf j (hj.trans (hp i)))

end Board
end Gauge
end Critical.Shield.Method.Vary
