import PaperAlignment.KineticMorrey
import PaperAlignment.KineticCharge

/-! The cloud gives a physical solution without assuming a Sobolev bound or a heat rate. -/
noncomputable section
namespace Critical.Modes.Anisotropic
open PAM4D FixedMass MeasureTheory Matrix Filter
open Form (H V grad)
open scoped Matrix ENNReal InnerProductSpace
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 145000
set_option maxRecDepth 3100

variable {B : KineticMatrix} (h : B.det ≠ 0)
local notation "μ" => (volume : Measure X)




open Shield.Alarm
variable {u v f : H} {s : ℝ} {hs : 0 < s} {D : X → ℝ} {a : ℝ}

theorem four_of_morrey (ha : 0 < a) (hn : ∀ᵐ x ∂μ, 0 ≤ D x)
    (hi : Integrable (fun x => D x * u x))
    (hw : WeakElliptic (Bᵀ*B) u (fun x =>
      (f - correction h hs u : H) x + rareFormFirstSource v D a u x))
    {ω M : ℝ} (hω : 0 < ω) (ht : ω ≤ 1) (hm : 0 ≤ M)
    (hc : ∀ (y : X) {r : ℝ}, 0 < r →
      (∫ t in Metric.closedBall y r, (u t)^2) ≤ M*r^(2*ω)) :
    MemLp (⇑u) 4 μ := by
  let F := unitary h f - rareEuclideanCorrection hs (unitary h u)
  have he := weak_pull h (unitary_coe h u) (pull_source h hs f u v a D) hw
  have hd := pull_added h hi
  have hi' := integrable_rareFormFirstSource (unitary h u) (potential h v)
    (D ∘ change h) a (Lp.memLp _) hd
  obtain ⟨C,β,hC,hβ,hr⟩ := Morrey.regular (u := unitary h u) (F := F)
    hi' he hω ht (mul_nonneg hm (Real.rpow_nonneg (by positivity) _)) (morrey_pull h hc)
  have hT := talenti_sharp_sobolev_four
  obtain ⟨du,hg,_,_⟩ := rare_form_energy_of_heat_rate_weakEquation hT (unitary h u) F hC hβ hr
    (potential h v) (D ∘ change h) (Lp.memLp _) ha ((quasi h).ae hn) hd he
  have h₄ := (hT (unitary h u) (fun i => du i) (Lp.memLp _) (fun i => Lp.memLp (du i)) hg).1
  have hp := pull_four (inv_det h) (u := unitary h u) h₄
  change MemLp (⇑(pull (inv_det h) (pull h u))) 4 μ at hp
  rwa [pull_left] at hp

def CubeTested (b : Cloud) (u v f : H) {s : ℝ} (hs : 0 < s) : Prop :=
  ∀ k : RareWeakPDETest,
    ⟪image (Bᵀ*B) k,u⟫_ℝ + ⟪k.asLp,correction h hs u⟫_ℝ -
      (∫ x, v x*k.value x*u x) + (∑' i, b.charge u k i) = ⟪k.asLp,f⟫_ℝ

theorem cube_cloud_solution {b : Cloud} (he : CubeTested h b u v f hs)
    {ω M : ℝ} (hω : 0 < ω) (ht : ω ≤ 1) (hm : 0 ≤ M)
    (hc : ∀ (y : X) {r : ℝ}, 0 < r →
      (∫ t in Metric.closedBall y r, (u t)^2) ≤ M*r^(2*ω)) :
    Nonempty (PhysicalSolution h v u f hs) := by
  obtain ⟨a,r,A,ha,ha',hr,hA,hsize,hcover⟩ := b.cover
  obtain ⟨hi,hj⟩ := rare_marked_L1_and_summability_of_morrey_covers u b.B b.centre
    ha ha' hr hA hω hm hc b.measurable hsize hcover
  let Q := rareSummedAddedPotential b.B
  have hn : ∀ᵐ x ∂μ, 0 ≤ Q x := by
    filter_upwards [ae_all_iff.2 b.nonnegative] with x hx
    exact tsum_nonneg hx
  have hQ := integrable_rareSummedAddedPotential_mul b.B u hi hj
  let L := correction h hs
  have hw : WeakElliptic (Bᵀ*B) u (fun x =>
      (f - L u : H) x + rareFormFirstSource v Q b.μ u x) := by
    have hh := weak_of_cube_tests (Bᵀ*B) u f L v (Lp.memLp v) b.B b.μ hi hj he
    intro k
    rw [hh k]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub f (L u)] with x hx
    change (f x-(L u) x+v x*u x-b.μ*Q x*u x)*k.value x =
      ((f-L u:H) x + rareFormFirstSource v Q b.μ u x)*k.value x
    rw [hx,Pi.sub_apply,rareFormFirstSource]
    ring
  exact ⟨⟨Q,b.μ,b.pos,hn,four_of_morrey h b.pos hn hQ hw hω ht hm hc,hQ,hw⟩⟩

end Critical.Modes.Anisotropic
