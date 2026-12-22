import Critical.JointHighLoss
import Critical.AlarmMaskPhysicalPair

/-! The two inverse-product terms use the same tested field, at
the actual earlier positive time. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source

namespace PointCut.Look
open Point.High Set

variable {b : Look Ω m} {K V : ℝ} {v : ℕ → Look Ω m}


namespace Journey
variable (a : Journey v W φ L B J rates e K)
    (ω : ℕ → Space Ω) {h : EuclideanRealL2}

def radii (d : ℕ) := Real.sqrt (a.depth d)

theorem radii_pos (d : ℕ) : 0 < a.radii d := Real.sqrt_pos.mpr (a.depth_pos _)

theorem radii_square (d : ℕ) : a.radii d ^ 2 = a.depth d := Real.sq_sqrt (a.depth_pos _).le

theorem radii_small (d : ℕ) : a.radii d ≤ 1*Alarm.shrink q^d := by
  rw [one_mul]
  refine le_of_sq_le_sq ?_ (pow_nonneg (shrink_pos q).le _)
  rw [radii_square,depth,← pow_mul,Nat.mul_comm d,pow_mul,shrink_sq,inv_pow,div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.mpr (pow_nonneg
    (add_pos zero_lt_one q.setup.ratio).le _)) a.pos.2

def vector (k : RareWeakPDETest) (p : ℕ × ℕ) : UnitTorusL2 :=
  radiusTime (v p.2).x • (a.testing ω).S p
    ((a.medium ω p).effective ((a.testing ω).test k p))

def seen (k : RareWeakPDETest) (p : ℕ × ℕ) : EuclideanRealL2 :=
  ((v p.2).window (ω p.2)).view (a.vector ω k p)

def WeakField (k : RareWeakPDETest) (w : ℕ → EuclideanRealL2) : Prop :=
  ∀ j g, Tendsto (fun n => ⟪a.seen ω k (j,n),g⟫_ℝ) atTop (𝓝 ⟪w j,g⟫_ℝ)

def Fields (h : EuclideanRealL2) : Prop :=
  ∀ k, ∃ w, a.WeakField ω k w ∧ Smears k h w a.radii (1/8)

theorem seen_inner (k : RareWeakPDETest) (p : ℕ × ℕ) (g : EuclideanRealL2) :
    ⟪a.seen ω k p,g⟫_ℝ =
      ⟪a.vector ω k p,((v p.2).window (ω p.2)).view.adjoint g⟫_ℝ :=
  (ContinuousLinearMap.adjoint_inner_right _ _ _).symm

theorem scaled_eq (k g : RareWeakPDETest) (p : ℕ × ℕ) :
    a.scaled ω k g p = (v p.2).pastTime p.1 / radiusTime (v p.2).x *
      ⟪a.seen ω k p,g.asLp⟫_ℝ := by
  have ht := Mass.pos (v p.2).x
  rw [seen_inner,vector,real_inner_smul_left,← mul_assoc,div_mul_cancel₀ _ ht.ne',
    real_pair,TestingScale.S,terminalSmoothing_inner_symmetric,Medium.symm_eff]
  rfl

theorem weak_vanishes (hf : a.Fields ω h) : a.Vanishes ω := by
  intro k g
  obtain ⟨w,hh,hk⟩ := hf k
  have he := hk.fixed a.radii_pos zero_le_one (shrink_pos q) (shrink_lt q) a.radii_small g
  have h₀ : Tendsto (fun p => ⟪a.seen ω k p,g.asLp⟫_ℝ) rareIteratedLimit
      (𝓝 (∫ y, h y*k.value y*g.asLp y)) :=
    tendsto_rareIteratedLimit_of_fixed_limits (b := fun j => ⟪w j,g.asLp⟫_ℝ)
      (fun j => hh j g.asLp) he
  have ht := (a.testing ω).small.mul h₀
  rw [zero_mul] at ht
  exact ht.congr' (.of_forall fun p => (a.scaled_eq ω k g p).symm)

theorem vector_bound (k : RareWeakPDETest) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ‖a.vector ω k (d,n)‖ ≤ C := by
  let D := 10*q.setup.δ
  let α : ℝ := 1/8
  let C := (Medium.ceiling α D+1)*(2*(1+α⁻¹)+1)
  have hd : 0 < D := mul_pos (by norm_num) q.setup.pos
  have ha : 0 < α := by unfold α; norm_num
  have hD := Medium.ceiling_nonneg ha hd
  have hC : 0 ≤ C := by unfold C; positivity
  have hs := a.depth_pos d
  refine ⟨C*‖k.asLp‖/(a.depth d/2),by positivity,?_⟩
  filter_upwards [(a.ratio d).eventually (lt_mem_nhds (half_lt_self hs))] with n hn
  let r := a.medium ω (d,n)
  obtain ⟨G,hG,hk,_⟩ := (a.valid n).record.origin.reference ((v n).prev d)
  let w := (v n).window (ω n)
  have ht := Mass.pos (v n).x
  have hh := r.tested_norm hG (hk.trans (matrixKinetic_eq_heat hG)) hd ha
    (a.prior n d) (w.view.adjoint k.asLp)
  rw [le_div_iff₀ (half_pos hs),vector,norm_smul,Real.norm_of_nonneg ht.le,
    mul_right_comm,mul_comm (radiusTime (v n).x)]
  have hr := (le_div_iff₀ ht).mp hn.le
  exact (mul_le_mul_of_nonneg_right hr (norm_nonneg _)).trans (hh.trans
    (mul_le_mul_of_nonneg_left (w.lift_norm _) hC))

end Journey
end PointCut.Look
end Critical.Shield.Method
