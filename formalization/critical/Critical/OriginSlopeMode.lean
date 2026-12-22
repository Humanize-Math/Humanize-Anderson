import Critical.OriginSlopeForm

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovBeamSlopeModeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovBeamSlopeModeTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 520000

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
namespace Shot



open Outer
variable (p : s.Shot y) (h : s.Room w)
local notation "c₀" => h.contact p.bound p.arc
local notation "k₀" => s.grid.firstFace y

theorem modeCost.four {X : Fin 4 → Ω → ℝ} (h : ∀ i, modeCost P (X i) C) :
    modeCost P (fun z => ∑ i, X i z) (4*C) := by
  have hh (t : Finset (Fin 4)) : modeCost P (fun z => ∑ i ∈ t, X i z) (t.card*C) := by
    induction t using Finset.induction_on with
    | empty => simpa using modeCost.const P 0
    | insert i t hi ih =>
      simp only [Finset.sum_insert hi,Finset.card_insert_of_not_mem hi,Nat.cast_add,
        Nat.cast_one,add_mul,one_mul,add_comm ((t.card:ℝ)*C)]
      exact (h i).add ih
  simpa using hh Finset.univ

theorem modeCost.linear {X : Fin 4 → Fin 4 → Ω → ℝ} (h : ∀ i j, modeCost P (X i j) C)
    (b : State) (hb : ‖kinetic b‖ ≤ 1) :
    modeCost P (fun z => -(∑ i, ∑ j, (G b - 1) i j*X i j z)) (4*(4*C)) := by
  have hi (i j) : modeCost P (fun z => (G b - 1) i j*X i j z) C :=
    ((h i j).mul _).relax (mul_le_of_le_one_left (h i j).2.pos (cube b hb i j))
  simpa using ((modeCost.four fun i => modeCost.four (hi i)).mul (-1))

def cellMode (i j : Fin 4) :=
  let X := fun l => Slope.vector (c₀) l _ h.cube
  (h.safe (k₀)).indicator (fun z => (Room.account (c₀).S (X i) (X j) z).re)

theorem matrix_mode (u : MatrixData) :
    p.responseMode h (kineticMove u) = fun z =>
      -(∑ i, ∑ j, (G (kineticMove u).2.1 - 1) i j*p.cellMode h i j z)
        - p.velocityMode h (kineticMove u) z := by
  ext z
  by_cases hz : z ∈ h.safe (k₀)
  · simp only [responseMode,velocityMode,cellMode,indicator_of_mem hz]
    exact Projection.response p h u z
  · simp [responseMode,velocityMode,cellMode,hz]

theorem matrix_identity (hw : ∀ᶠ u in 𝓝 w, s.Room u) (σ : ℝ)
    (hp : Pilot (Seed.product P) (p.centeredMode h) (baseMode h) w.2.1.2.1)
    (hx : ∀ i j, modeCost (Seed.product P) (p.cellMode h i j) (w.2.1.2.1/1000))
    (hv : ∀ u : MatrixData, ‖u‖ ≤ 1 →
      modeCost (Seed.product P) (p.velocityMode h (kineticMove u)) (w.2.1.2.1/1000)) :
    let T := p.varianceRow h hw σ
    ∀ u : MatrixData, |T (0,0,0,u)| ≤ w.2.1.2.1^2 * ‖u‖ := by
  intro T
  have hh (u : MatrixData) (hu : ‖u‖ ≤ 1) : |T (0,0,0,u)| ≤ w.2.1.2.1^2 := by
    have hc := (modeCost.linear hx (kineticMove u).2.1 hu).sub (hv u hu)
    unfold T
    rw [variance_mode,matrix_forward,matrix_mode]
    exact (hp.cross hc).2.trans (by nlinarith only [sq_nonneg w.2.1.2.1])
  intro u
  by_cases hn : u = 0
  · subst u
    change |T 0| ≤ _
    simp
  let v := ‖u‖⁻¹ • u
  have hv : ‖v‖ ≤ 1 := by simp [v,norm_smul,hn]
  have hu : (0,0,0,u) = ‖u‖ • ((0,0,0,v) : Velocity MatrixData) := by
    simp [Prod.smul_mk,v,smul_inv_smul₀ (norm_ne_zero_iff.mpr hn)]
  rw [hu,map_smul,smul_eq_mul,abs_mul,abs_of_nonneg (norm_nonneg _),mul_comm]
  exact mul_le_mul_of_nonneg_right (hh v hv) (norm_nonneg _)

omit [MeasurableSpace Ω] in
theorem cell_bound {S : ℝ} {X Y : (ℕ → Ω) → Op} (ha : 1 ≤ A)
    (hs : Real.exp (-(4*A)) ≤ S) (hx : ∀ z, ‖X z unitVector‖ ≤ A^3)
    (hy : ∀ z, ‖Y z unitVector‖ ≤ A^3) (z : ℕ → Ω) :
    |(Room.account S X Y z).re| ≤ Real.exp (10*A) := by
  have hh : A ≤ Real.exp A := by linarith only [Real.add_one_le_exp A]
  have hp := zero_lt_one.trans_le ha
  have ht := (Real.exp_pos _).trans_le hs
  have hh' : A^3 ≤ Real.exp (3*A) := by
    rw [show (3:ℝ)*A = A+A+A by ring,Real.exp_add,Real.exp_add]
    simpa only [pow_succ,pow_zero,one_mul] using pow_le_pow_left₀ hp.le hh 3
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [Room.account,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg ht.le]
  have hv := (norm_inner_le_norm (𝕜 := ℂ) (X z unitVector) (Y z unitVector)).trans
    (mul_le_mul ((hx z).trans hh') ((hy z).trans hh') (norm_nonneg _) (Real.exp_pos _).le)
  exact (mul_le_mul (inv_anti₀ (Real.exp_pos _) hs) hv (norm_nonneg _) (by positivity)).trans_eq
    (by rw [← Real.exp_neg,← Real.exp_add,← Real.exp_add];congr 1;ring)

end Shot
end Gauge
end Critical.Shield.Method.Vary

