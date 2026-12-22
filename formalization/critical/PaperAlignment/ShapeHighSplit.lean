import PaperAlignment.ShapeHighScreen
import PaperAlignment.ShapeHighTight

/-! Split the physical equation at moving earlier times. The chosen subsequence carries its own mollifier at each time. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeHighVanishN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {χ : ℕ → UnitTorusMollifier}
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source

namespace PointCut.Look
open Point.High Set

variable {b : Look Ω m} {K V : ℝ} {v : ℕ → Look Ω m}

namespace Voyage
variable (a : Voyage v W χ L B J rates e K)
    {ω : ℕ → Space Ω}

include a in
theorem cancellation (hz : ∀ᶠ n in atTop, ω n ∉ (v n).alarms)
    (c : Lens) (d : ℕ) :
    ∀ᶠ n in atTop, ∀ u, (v n).added d (ω n) ((v n).localizer c u) = 0 := by
  let ℓ := Real.sqrt (a.depth d)
  have hl : 0 < ℓ := Real.sqrt_pos.mpr (a.depth_pos _)
  have hh : Tendsto (fun n => (v n).N^23) atTop atTop :=
    (tendsto_pow_atTop (by decide : (23:ℕ) ≠ 0)).comp a.large
  have he := (a.ratio d).sqrt
  filter_upwards [hz,hh.eventually_gt_atTop 2,hh.eventually_gt_atTop (2+c.width/(ℓ/2)),
    he.eventually (lt_mem_nhds (half_lt_self hl))] with n hn h₁ h₂ ht
  intro u
  apply (a.valid n).added_zero hn h₁.le c d _ u
  have hx : c.width < ((v n).N^23-2)*(ℓ/2) :=
    (div_lt_iff₀ (half_pos hl)).mp (by linarith only [h₂])
  have hy := hx.trans_le (mul_le_mul_of_nonneg_left ht.le (sub_nonneg.mpr h₁.le))
  rw [Real.sqrt_div (show 0 ≤ (v n).pastTime d from ((v n).a.r.pos _).le),radiusTime,
    Real.sqrt_sq (Real.exp_pos _).le,← mul_div_assoc,lt_div_iff₀ (Real.exp_pos _)] at hy
  linarith only [hy]

include a in
theorem eliminate (hz : ∀ᶠ n in atTop, ω n ∉ (v n).alarms)
    (d : ℕ) (f : EuclideanRealL2) :
    Tendsto (fun n => radiusTime (v n).x • (v n).added d (ω n) ((v n).solution (ω n) f))
      atTop (𝓝 0) := by
  let t (n : ℕ) := radiusTime (v n).x
  let r (n : ℕ) := (v n).pastTime d
  let u n := (v n).solution (ω n) f
  let V n := (v n).added d (ω n)
  let A := (↑d+2) * (4*q.setup.M)
  have hA : 0 ≤ A := by have := q.setup.nonneg; unfold A; positivity
  have ht : Tendsto (fun n => r n * ‖V n (u n)‖) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    let δ := ε/(A+1)
    have hd : 0 < δ := by unfold δ; positivity
    obtain ⟨c,hc⟩ := vary_localized a.valid a.large ω f hd
    filter_upwards [hc,a.cancellation hz c d] with n hn ha
    have hr : 0 < r n := (v n).a.r.pos _
    have hb : r n * ‖V n‖ ≤ A := (a.valid n).added_norm _ d
    let y := (v n).localizer c (u n)
    have hy : V n (u n) = V n (u n-y) := by rw [map_sub,show V n y = 0 from ha _,sub_zero]
    rw [dist_zero_right,Real.norm_of_nonneg (mul_nonneg hr.le (norm_nonneg _)),hy]
    refine (mul_le_mul_of_nonneg_left ((V n).le_opNorm _) hr.le).trans_lt ?_
    rw [← mul_assoc]
    refine (mul_le_mul hb hn.2 (norm_nonneg _) hA).trans_lt ?_
    have he : δ*(A+1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith only [he,hd]
  have hw := ht.div (a.ratio d) (a.depth_pos d).ne'
  rw [zero_div] at hw
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (hw.congr fun n => ?_)
  have hr : 0 < r n := (v n).a.r.pos _
  have hs : 0 < t n := Mass.pos _
  change r n*‖V n (u n)‖/(r n/t n) = ‖t n • V n (u n)‖
  rw [norm_smul,Real.norm_of_nonneg hs.le]
  field_simp
  ring

end Voyage
end PointCut.Look
end Critical.Shield.Method
end

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeHighSplitN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {χ : ℕ → UnitTorusMollifier}
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source

namespace PointCut.Look
open Point.High Set

variable {b : Look Ω m} {K V : ℝ} {v : ℕ → Look Ω m}

namespace Voyage
variable (a : Voyage v W χ L B J rates e K)
    (ω : ℕ → Space Ω)

include a in
theorem earlier (n d : ℕ) : (v n).prev d < (v n).j := by
  have hh := a.positive n
  unfold prev
  omega

include a in
theorem earlier_mesh (n d : ℕ) : (v n).prev d < (v n).a.r.k :=
  (a.earlier n d).trans_le (a.valid n).level

include a in
theorem prior (n d : ℕ) : (v n).pastTime d ≤ 1 :=
  (v n).a.r.unit _ (a.earlier_mesh n d)

def medium (p : ℕ × ℕ) : Medium (v p.2).a.a ((v p.2).a.pre ((v p.2).prev p.1)).ref
    ((v p.2).pastTime p.1) (10*q.setup.δ) :=
  let b := v p.2
  let k := b.prev p.1
  let z := ω p.2
  let hk := a.earlier_mesh p.2 p.1
  let D := b.a.pre k
  let step := Classical.choice (stage D z (show 0 < b.pastTime p.1 from b.a.r.pos _)
    (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
    ((a.valid p.2).record.origin.regular.gap k hk _ (b.a.r.step k hk).1 le_rfl z))
  ⟨D.V z,D.symm z,step⟩

include a in
theorem principal (n i : ℕ) :
    ((v n).a.pre i).ref.D = (v n).a.a.D := by
  obtain ⟨G,hG,hk,ha⟩ := (a.valid n).record.origin.reference i
  rw [hk,ha,matrixKinetic_eq_heat]

theorem screened (p : ℕ × ℕ) :
    let b := v p.2
    let d := p.1
    let u := b.a.pre (b.prev d)
    (a.medium ω p).effective =
      effectivePotential (Mass.green b.a.a (b.pastTime d)) (-u.V (ω p.2)) := by
  intro b d u
  have hd : u.ref.D = b.a.a.D := a.principal _ _
  have hi : IsDomainInverse b.a.a.D u.ref.G := by rw [← hd]; exact u.ref.inv
  have he (y) : Local.op b.a.a (u.A (ω p.2)) (b.pastTime d) y =
      Local.op b.a.a b.a.a.D (b.pastTime d) y + u.V (ω p.2) (y:UnitTorusL2) := by
    rw [Local.op_apply,Local.op_apply,Sample.apply,hd,add_right_comm]
  exact (Mass.frozen (Mass.inverse b.a.a hi (t := b.pastTime d))
    (a.medium ω p).step.eqn he).2.symm

def lifted (k : RareWeakPDETest) (p : ℕ × ℕ) :=
  (a.medium ω p).state ((a.testing ω).test k p)

def drift (k : RareWeakPDETest) (p : ℕ × ℕ) :=
  a.lifted ω k p - (a.testing ω).test k p

def forcing (b : Look Ω m) (z : Space Ω) (f : EuclideanRealL2) :=
  (b.window z).view.adjoint f -
    ((radiusTime b.x:ℝ):ℂ) • Screen.corr b.a.a (radiusTime b.x) (b.solution z f)

def bulk (k : RareWeakPDETest) (f : EuclideanRealL2) (p : ℕ × ℕ) :=
  let b := v p.2
  radiusTime b.x * (⟪(a.testing ω).test k p,(a.medium ω p).effective
    (Mass.heat b.a.a (b.pastTime p.1) (b.solution (ω p.2) f))⟫_ℂ).re

def moved (k : RareWeakPDETest) (f : EuclideanRealL2) (p : ℕ × ℕ) :=
  let b := v p.2
  let z := ω p.2
  ⟪a.lifted ω k p,radiusTime b.x • b.added p.1 z (b.solution z f)⟫_ℝ

def loss (k : RareWeakPDETest) (f : EuclideanRealL2) (p : ℕ × ℕ) :=
  ⟪a.drift ω k p,forcing (v p.2) (ω p.2) f⟫_ℝ

theorem split (k : RareWeakPDETest) (f : EuclideanRealL2) (p : ℕ × ℕ) :
    (v p.2).product (ω p.2) f ((a.testing ω).test k p) =
      a.bulk ω k f p + a.loss ω k f p - a.moved ω k f p := by
  let b := v p.2
  let z := ω p.2
  let w := b.window z
  let t := radiusTime b.x
  let u := (a.valid p.2).response z f
  let y := (a.testing ω).test k p
  let r := a.medium ω p
  let l := Screen.corr b.a.a t (u:UnitTorusL2)
  let Y (_ : ℕ) := b.added p.1 z (u:UnitTorusL2)
  have he : ((b.a.pre (b.prev p.1)).ref.D u) + r.U u +
      (∑ i ∈ Finset.range 1, Y i) + l = ((t⁻¹:ℝ):ℂ) • w.view.adjoint f := by
    have hi : Local.op b.a.a ((b.a.pre b.j).A z) t u =
        ((t⁻¹:ℝ):ℂ) • w.view.adjoint f := ((a.valid p.2).solve z).apply_inverse _
    rw [Local.op_apply,Sample.apply,a.principal] at hi
    rw [a.principal,Finset.sum_range_one]
    change b.a.a.D u + (b.a.pre (b.prev p.1)).V z u +
      ((b.a.pre b.j).V z u - (b.a.pre (b.prev p.1)).V z u) + l = _
    rw [add_assoc _ ((b.a.pre (b.prev p.1)).V z u),add_sub_cancel]
    exact hi
  have hh := r.split (a.principal _ _) y u (w.view.adjoint f) l Y 1 (Mass.pos b.x) he
  rw [Finset.sum_range_one,a.principal] at hh
  have ht := (a.valid p.2).test z f y
  have hx : t*(⟪y,b.a.a.D u⟫_ℂ).re + t*(⟪y,l⟫_ℂ).re =
      (⟪y,w.view.adjoint f⟫_ℂ).re + b.product z f y := ht
  rw [hx] at hh
  rw [moved,real_inner_smul_right,real_pair,loss,real_pair]
  have hu : b.product z f y = t*(⟪y,r.effective (Mass.heat b.a.a (b.pastTime p.1) u)⟫_ℂ).re +
      (⟪r.state y-y, w.view.adjoint f - (t:ℂ) • l⟫_ℂ).re -
        t*(⟪r.state y,Y 0⟫_ℂ).re := by
    linarith only [hh]
  dsimp only [bulk, drift, lifted, forcing]
  rw [(a.valid p.2).solution_eq]
  exact hu

end Voyage
end PointCut.Look
end Critical.Shield.Method
end

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeHighDriftN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {χ : ℕ → UnitTorusMollifier}
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source

namespace PointCut.Look
open Point.High Set

variable {b : Look Ω m} {K V : ℝ} {v : ℕ → Look Ω m}


namespace Voyage
variable (a : Voyage v W χ L B J rates e K)
    (ω : ℕ → Space Ω)

theorem lifted_norm (k : RareWeakPDETest) (p : ℕ × ℕ) :
    ‖a.lifted ω k p‖ ≤ Medium.ceiling (1/8) (10*q.setup.δ) * ‖k.asLp‖ := by
  let η := 10*q.setup.δ
  have hd : 0 < η := mul_pos (by norm_num) q.setup.pos
  have hu : 0 < (1:ℝ)/8 := by norm_num
  obtain ⟨G,hG,hk,_⟩ := (a.valid p.2).record.origin.reference ((v p.2).prev p.1)
  let r := a.medium ω p
  let w := (v p.2).window (ω p.2)
  exact (r.test_uniform hG (hk.trans (matrixKinetic_eq_heat hG)) hd hu
    (a.prior _ _) (w.view.adjoint k.asLp)).trans
      (mul_le_mul_of_nonneg_left (w.lift_norm _) (Medium.ceiling_nonneg hu hd))

theorem moved_zero (hz : ∀ᶠ n in atTop, ω n ∉ (v n).alarms)
    (k : RareWeakPDETest) (f : EuclideanRealL2) :
    Tendsto (a.moved ω k f) rareIteratedLimit (𝓝 0) := by
  refine tendsto_rareIteratedLimit_of_fixed_limits (b := fun _ => 0) ?_ tendsto_const_nhds
  intro d
  let C := Medium.ceiling (1/8) (10*q.setup.δ) * ‖k.asLp‖
  have hh := (a.eliminate hz d f).norm.const_mul C
  rw [norm_zero,mul_zero] at hh
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
    (fun n => ?_) hh)
  exact (norm_inner_le_norm (𝕜 := ℝ) (a.lifted ω k (d,n)) _).trans
    (mul_le_mul_of_nonneg_right (a.lifted_norm ω k _) (norm_nonneg _))

theorem drift_bound (k : RareWeakPDETest) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ p in rareIteratedLimit, ‖a.drift ω k p‖ ≤ C := by
  let D := Medium.ceiling (1/8) (10*q.setup.δ)
  have hD : 0 ≤ D := Medium.ceiling_nonneg (by norm_num) (mul_pos (by norm_num) q.setup.pos)
  refine ⟨D*‖k.asLp‖ + ‖k.asLp‖,by positivity,.of_forall fun p => ?_⟩
  exact (norm_sub_le _ _).trans (add_le_add (a.lifted_norm ω k p)
    (((a.testing ω).contract _ _).trans (((v p.2).window (ω p.2)).lift_norm _)))

def scaled (k g : RareWeakPDETest) (p : ℕ × ℕ) :=
  (v p.2).pastTime p.1 * (⟪(a.testing ω).test k p,
    (a.medium ω p).effective ((a.testing ω).test g p)⟫_ℂ).re

def Vanishes : Prop :=
  ∀ k g, Tendsto (a.scaled ω k g) rareIteratedLimit (𝓝 0)

theorem weak_drift (hs : a.Vanishes ω) (k g : RareWeakPDETest) :
    Tendsto (fun p => ⟪a.drift ω k p,((v p.2).window (ω p.2)).view.adjoint g.asLp⟫_ℝ)
      rareIteratedLimit (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := a.drift_bound ω k
  let r := a.testing ω
  let E := TestingScale.energy g
  have ht := ((r.small.mul_const E).const_mul (4+r.α)).const_mul C
  rw [zero_mul,mul_zero,mul_zero] at ht
  apply (hs k g).congr_dist
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg)
    ((hb.and (iterated_second.eventually (r.ready g))).mono ?_) ht
  intro p h
  obtain ⟨h₀,u,hu,_,_,hD⟩ := h
  obtain ⟨G,hG,hk,_⟩ := (a.valid p.2).record.origin.reference ((v p.2).prev p.1)
  let m₀ := a.medium ω p
  have hl := m₀.displacement r.nonnegative hG (hk.trans (matrixKinetic_eq_heat hG))
    (r.test k p) u
  have ha := r.nonnegative
  have he : (a.testing ω).test g p = terminalSmoothing r.α ((v p.2).pastTime p.1)
      r.nonnegative m₀.step.pos u := by
    rw [hu]
    rfl
  rw [dist_comm,dist_eq_norm,scaled,he,← hu]
  refine hl.trans (mul_le_mul h₀ (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (mul_nonneg (by positivity) (mul_nonneg m₀.step.pos.le (norm_nonneg _))) hC)
  let w := (v p.2).window (ω p.2)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hD (div_pos m₀.step.pos w.pos).le)
  rw [← mul_assoc,div_mul_cancel₀ _ w.pos.ne']
  exact le_rfl

end Voyage
end PointCut.Look
end Critical.Shield.Method
end

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeHighLossN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {χ : ℕ → UnitTorusMollifier}
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source

namespace PointCut.Look
open Point.High Set

variable {b : Look Ω m} {K V : ℝ} {v : ℕ → Look Ω m}


namespace Voyage
variable (a : Voyage v W χ L B J rates e K)
    (ω : ℕ → Space Ω) {R : Point.High.Inverse}

private theorem weak_pair {w : ℕ → Window} {u y : ℕ × ℕ → UnitTorusL2}
    {K : ℝ} (hK : 0 ≤ K) (hu : ∀ᶠ p in rareIteratedLimit, ‖u p‖ ≤ K)
    (ht : ∀ g : RareWeakPDETest, Tendsto (fun p => ⟪u p,(w p.2).view.adjoint g.asLp⟫_ℝ)
      rareIteratedLimit (𝓝 0)) {f : EuclideanRealL2}
    (hy : Tendsto (fun p => y p-(w p.2).view.adjoint f) rareIteratedLimit (𝓝 0)) :
    Tendsto (fun p => ⟪u p,y p⟫_ℝ) rareIteratedLimit (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε/3/(K+1)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨k,hk⟩ := denseRange_rareWeakPDETest_asLp.exists_dist_lt f hd
  rw [dist_eq_norm] at hk
  filter_upwards [hu,Metric.tendsto_nhds.mp hy δ hd,
    Metric.tendsto_nhds.mp (ht k) (ε/3) (by positivity)] with p hp h' h''
  rw [dist_zero_right] at h' h'' ⊢
  let V := (w p.2).view.adjoint
  have he : y p = (y p - V f) + V (f-k.asLp) + V k.asLp := by
    rw [map_sub]
    abel
  have h₀ : ‖V (f-k.asLp)‖ < δ := ((w p.2).lift_norm _).trans_lt hk
  rw [he,inner_add_right,inner_add_right]
  refine (norm_add_le _ _).trans_lt ((add_le_add (norm_add_le _ _) le_rfl).trans_lt ?_)
  have ha := (norm_inner_le_norm (𝕜 := ℝ) (u p) (y p - V f)).trans
    (mul_le_mul hp h'.le (norm_nonneg _) hK)
  have hb := (norm_inner_le_norm (𝕜 := ℝ) (u p) (V (f-k.asLp))).trans
    (mul_le_mul hp h₀.le (norm_nonneg _) hK)
  have hc : δ*(K+1) = ε/3 := div_mul_cancel₀ _ (by positivity)
  change ‖⟪u p,V k.asLp⟫_ℝ‖ < ε/3 at h''
  linarith only [ha,hb,h'',hd,hc]



include a in
theorem compact (hl : Limits v ω R) (f : EuclideanRealL2) :
    Tendsto (fun n => radiusTime (v n).x • Screen.corr (v n).a.a (radiusTime (v n).x)
      ((v n).solution (ω n) f) - ((v n).window (ω n)).view.adjoint
        (rareEuclideanCorrection zero_lt_one (R f))) atTop (𝓝 0) := by
  let w n := (v n).window (ω n)
  let t n := radiusTime (v n).x
  let u n := (v n).solution (ω n) f
  have hs (n) : 0 < t n := Mass.pos _
  have ht : Tendsto (fun n => t n/(w n).t) atTop (𝓝 1) :=
    tendsto_const_nhds.congr fun n => (div_self (hs n).ne').symm
  have hb (n) : ‖u n‖ ≤ β⁻¹*‖f‖ := (a.valid n).bound (ω n) f
  have hn := Window.free_compact (w := w) (a.testing ω).period hs zero_lt_one ht
    (fun n => (a.valid n).response_real (ω n) f) hb (hl.vary_response a.valid f)
    (fun _ => vary_tight a.valid a.large ω f)
  obtain ⟨G,hG,hg,ha⟩ := vary_matrices a.valid a.large
  let D n := Screen.corr (matrixHeat (G n) (hG n)) (t n) -
    freeCorrection 1 (t n) zero_lt_one (hs n)
  have hm : Tendsto (fun n => t n * ‖D n‖ * (β⁻¹*‖f‖)) atTop (𝓝 0) := by
    simpa only [D,zero_mul] using (scaled_corr hG hg hs hs zero_lt_one ht).mul_const (β⁻¹*‖f‖)
  refine hn.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hm)
  change dist (t n • freeCorrection 1 (t n) zero_lt_one (hs n) (u n) - _)
    (t n • Screen.corr (v n).a.a (t n) (u n) - _) ≤ _
  rw [dist_comm,dist_eq_norm,sub_sub_sub_cancel_right,← smul_sub,
    ← ContinuousLinearMap.sub_apply,norm_smul,Real.norm_of_nonneg (hs n).le,ha,mul_assoc]
  refine mul_le_mul_of_nonneg_left (((D n).le_opNorm _).trans ?_) (hs n).le
  exact mul_le_mul_of_nonneg_left (hb n) (norm_nonneg _)

theorem loss_zero (hl : Limits v ω R) (hs : a.Vanishes ω)
    (k : RareWeakPDETest) (f : EuclideanRealL2) :
    Tendsto (a.loss ω k f) rareIteratedLimit (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := a.drift_bound ω k
  let w n := (v n).window (ω n)
  let G := rareEuclideanCorrection zero_lt_one (R f)
  let Y (p : ℕ × ℕ) := forcing (v p.2) (ω p.2) f
  have hc := (a.compact ω hl f).comp iterated_second
  have hy : Tendsto (fun p => Y p-(w p.2).view.adjoint (f-G)) rareIteratedLimit (𝓝 0) := by
    have ht := hc.neg
    rw [neg_zero] at ht
    refine ht.congr' (.of_forall fun p => ?_)
    dsimp only [Function.comp_def,Y,G,forcing,w]
    rw [map_sub,sub_sub_sub_cancel_left,Complex.coe_smul,neg_sub]
  exact weak_pair (w := w) hC hb (a.weak_drift ω hs k) hy

end Voyage
end PointCut.Look
end Critical.Shield.Method
end
