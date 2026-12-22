import Critical.JointHighBound
import FixedMass.RareOrdinaryWeakSource
import FixedMass.RareOrdinaryCutoffProbeLimit

/-! The limiting weak equation on compact tests yields the two
resolvent identities needed at the point probes. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Filter Set Function
open scoped FixedMass InnerProductSpace ContinuousMap Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000


namespace Point.High

abbrev correction := rareEuclideanCorrection zero_lt_one

structure Probe (τ : ℝ) (x : Coordinates 4) where
  K : EuclideanRealL2
  P : EuclideanRealL2
  kernel : ⇑K =ᵐ[volume] fun z => euclideanHeat4 τ (x-z)
  test : ∀ k : RareWeakPDETest,
    ⟪k.asLp,P⟫_ℝ = ⟪k.negativeLaplacianAsLp,K⟫_ℝ + ⟪k.asLp,correction K⟫_ℝ

abbrev Inverse := EuclideanRealL2 →L[ℝ] EuclideanRealL2

structure Equation (h : EuclideanRealL2) (R : Inverse) : Prop where
  symmetric : ∀ f g, ⟪f,R g⟫_ℝ = ⟪R f,g⟫_ℝ
  regular : ∀ f : RareWeakPDETest, ∃ C β : ℝ, 0 ≤ C ∧ 0 < β ∧
    ∀ t : ℝ, 0 < t → t ≤ 1 → ‖rareEuclideanHeatAtTime t (R f.asLp)-R f.asLp‖ ≤ C*t^β
  weak : ∀ f k : RareWeakPDETest,
    ⟪k.negativeLaplacianAsLp,R f.asLp⟫_ℝ + ⟪k.asLp,correction (R f.asLp)⟫_ℝ -
      (∫ x, h x*k.value x*R f.asLp x) = ⟪k.asLp,f.asLp⟫_ℝ

variable {τ : ℝ} {x y : Coordinates 4} {h : EuclideanRealL2} {R : Inverse}

def entry (p : Probe τ x) (q : Probe τ y) (R : Inverse) :=
  ⟪p.P,R q.P⟫_ℝ - ⟪p.P,q.K⟫_ℝ

private theorem identity (hT : TalentiSharpSobolev4) (hτ : 0 < τ)
    (hs : ‖h‖ ≤ 1/2*Real.sqrt sobolevSq) (he : Equation h R) (p : Probe τ x) :
    ∃ f : EuclideanRealL2, (⇑f =ᵐ[volume] fun z => euclideanHeat4 τ (x-z)*h z) ∧
      R p.P = p.K + R f := by
  obtain ⟨f,hf,_⟩ := exists_euclideanHeat4_mul_L2 (a := 0) hτ x h
  have hp (v) : 0 ≤ ⟪v,correction v⟫_ℝ := rareEuclideanCorrection_form_nonneg zero_lt_one v
  have ht : Real.sqrt (∫ z, (h z)^2) ≤ (1-(1/2:ℝ))*Real.sqrt sobolevSq := by
    have hh : (∫ z, (h z)^2) = ‖h‖^2 := by
      rw [← real_inner_self_eq_norm_sq,L2.inner_def]
      simp only [RCLike.inner_apply,RCLike.conj_to_real,pow_two]
    rwa [hh,Real.sqrt_sq (norm_nonneg _),show (1-(1/2:ℝ))=1/2 by norm_num]
  have hL₄ := rareOrdinary_form_domain_of_all_sources hT R correction h
    (by norm_num : (0:ℝ) < 1/2) (by norm_num) ht hp he.regular he.weak
  refine ⟨f,hf,rareOrdinary_resolvent_identity_of_weak_probes hT R correction h
    (by norm_num : (0:ℝ) < 1/2) (by norm_num) ht hp
    (rareOrdinary_weak_tests_of_all_sources R correction h he.weak) hL₄
    p.P p.K f (memLp_four_of_euclideanHeat4_coe hτ x p.K p.kernel) p.test ?_⟩
  filter_upwards [hf,p.kernel] with z h₁ h₂
  rw [h₁,h₂,mul_comm]

theorem Equation.response (he : Equation h R) (hT : TalentiSharpSobolev4) (hτ : 0 < τ)
    (hs : ‖h‖ ≤ 1/2*Real.sqrt sobolevSq) (p : Probe τ x) (q : Probe τ y) :
    Response τ R h x y (entry p q R) := by
  obtain ⟨f,hf,hp⟩ := identity hT hτ hs he p
  obtain ⟨g,hg,hq⟩ := identity hT hτ hs he q
  refine ⟨f,g,hf,hg,?_⟩
  rw [entry,rare_ordinary_kernel_resolvent_identity R he.symmetric p.P q.P p.K q.K f g hp hq,
    L2.inner_def]
  apply congrArg (· + ⟪f,R g⟫_ℝ)
  apply integral_congr_ae
  filter_upwards [p.kernel,hg] with z hk hl
  rw [hk,hl]
  change (euclideanHeat4 τ (y-z)*h z)*euclideanHeat4 τ (x-z) = _
  ring

end Point.High
end Critical.Shield.Alarm

