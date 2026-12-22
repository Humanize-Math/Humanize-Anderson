import Critical.TangentThirdDebited

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovTouchFourthCubicSourcesInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovTouchFourthCubicSourcesTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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
variable {n : ℕ} {C : ℝ}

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
variable {E : Set (ℕ → Ω)} {x x' : UnitTorus} 



open scoped ComplexConjugate
open Room
namespace Shot



open Outer
variable (p : s.Shot y) (h : s.Room w)
local notation "c₀" => h.contact p.bound p.arc
local notation "k₀" => s.grid.firstFace y

open RollingNoise.Six Outer.Residual.Touch

open Outer.Start Outer.Modulation
local notation "ν₁" => Seed.product P
local notation "E₀" => h.safe k₀
local notation "X₀" => allowance β A
local notation "D₀" => (q.setup.potential+1)*startFactor B
variable {Y : ℝ} {d₀ : JetSplit φ}

variable {p h} {t : ℝ} {M₀ : (ℕ → Ω) → Op}
local notation "g₀" => h.data.g


local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1
open Tangent.Cubic (System Slot Price charge)


open Outer.Residual.ThirdLocal
variable {U : ℝ} {Y₀ : I → I → (ℕ → Ω) → ℂ}

theorem Direct.form (hg : Guard (c₀) A)
    (he : (ν₀).real (E₀)ᶜ ≤ Real.exp (-100*A)) {H₀ : Hamiltonian}
    (hc : C ≤ 256) (hf : FormAt (c₀) σ C H₀)
    (hv : p.directPair h v = -responsePair (c₀) H₀)
    (hp : (∀ i j, InFourth (ν₁) (responsePair (c₀) H₀ i j)) ∧
      Price (c₀).S U (assembled (ν₁) (c₀).field (responsePair (c₀) H₀))) :
    p.Direct h v U := by
  let F := responsePair (c₀) H₀
  refine ⟨(-1:ℝ) • F,?_,fun i j => (hp.1 i j).smul (-1),?_,?_⟩
  · rw [hv,neg_one_smul]
    exact fun _ _ => .refl _ _
  · rw [neg_one_smul]
    intro i j
    have ha := hg.large
    exact (ClipFee.fixed (by linarith only [ha]) (h.safe_meas p.bound) he
      (X:=F i j) (fun z => hg.form hf hc z i j)).minus
  have hh : assembled (ν₁) (c₀).field ((-1:ℝ) • F) =
      (-1:ℝ) • assembled (ν₁) (c₀).field F := by
    funext k
    simp only [assembled,Pi.smul_apply,Outer.Residual.triple_smul,smul_add]
  rw [hh]
  simpa only [abs_neg,abs_one,one_mul] using hp.2.scale (-1)

def RoughAt (h : s.Room w) (v : Input) :=
  ∃ R : (ℕ → Ω) → ℝ, Paid (ν₁) R (Real.exp (-100*A)) ∧ (∀ z, 0 ≤ R z) ∧
    ∀ᵐ z ∂ν₀, ‖h.roughJet v z‖^2 ≤ 4*(Real.exp (4*A))^2 + R z

theorem Direct.rough (hg : Guard (c₀) A)
    (he : (ν₀).real (E₀)ᶜ ≤ Real.exp (-100*A)) (hr : RoughAt h v)
    (hc : Trajectory.Body.kinetic v.2.1 = 0) (hm : v.2.1.1 = 0)
    (hv : ∀ i j, p.directPair h v i j =ᵐ[ν₀] Y₀ i j)
    (hf : ∀ i j, InFourth (ν₁) (Y₀ i j))
    (hp : Price (c₀).S U (assembled (ν₁) (c₀).field Y₀)) :
    p.Direct h v U := by
  obtain ⟨R,hR,hn,hv'⟩ := hr
  refine ⟨Y₀,hv,hf,fun i j => ?_,hp⟩
  have ha := hg.large
  have ht := toll_one (c₀).positive j
  have hh (z) : ‖p.directPair h v i j z‖ ≤ Real.exp (2*A)*‖h.roughJet v z‖ := by
    rw [directPair,trivial_kinetic p h hc,zero_add,hm,Complex.ofReal_zero,
      zero_smul,zero_add,norm_neg,Outer.Residual.variation]
    refine (norm_inner_le_norm _ _).trans ((mul_le_mul (hg.state z i)
      (((h.roughJet v z).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hg.state z j)
        (norm_nonneg _))) (norm_nonneg _) (Real.exp_pos _).le).trans_eq ?_)
    rw [two_mul,Real.exp_add]
    ring
  apply ClipFee.envelope (by linarith only [ha]) (h.safe_meas p.bound) he hR
  filter_upwards [hv i j,hv'] with z hz hz'
  rw [← hz]
  refine (pow_le_pow_left₀ (norm_nonneg _) (hh z) 2).trans ?_
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left hz' (sq_nonneg _)).trans ?_
  rw [mul_add]
  have h₀ : Real.exp (8*A) ≤ Real.exp (8*A)*tollWeight (c₀).S j :=
    le_mul_of_one_le_right (Real.exp_pos _).le ht
  apply add_le_add
  · refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le h₀ 2)
    have h₁ : 2 ≤ Real.exp (2*A) := by linarith only [ha,Real.add_one_le_exp (2*A)]
    have h₂ : Real.exp (2*A)*(2*Real.exp (4*A)) ≤ Real.exp (8*A) := by
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₁
        (Real.exp_pos _).le) (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add,← Real.exp_add]
      congr 1;ring
    exact le_trans (le_of_eq (by ring)) (pow_le_pow_left₀ (by positivity) h₂ 2)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le
    ((Real.exp_le_exp.mpr (by linarith only [ha] : 2*A ≤ 8*A)).trans h₀) 2) (hn z)
end Shot
end Gauge
end Critical.Shield.Method.Vary
