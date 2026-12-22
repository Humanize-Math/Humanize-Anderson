import Critical.AlarmMaskDiagonal

/-! Vanishing tested moments of the screened field imply weak
vanishing of the test displacement. A strong competing vector
may vary with the two scales. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}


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

namespace Series
variable {x : Series v z} {a : TestingScale (windows v z)}

def drift (x : Series v z) (d : ℕ) (a : TestingScale (windows v z))
    (k : RareWeakPDETest) (p : ℕ × ℕ) :=
  x.moved d a false k p - a.test k p

def scaled (x : Series v z) (d : ℕ) (a : TestingScale (windows v z))
    (k g : RareWeakPDETest) (p : ℕ × ℕ) :=
  a.τ p * (⟪a.test k p,((x.track p.2).medium (d+p.1)).effective (a.test g p)⟫_ℂ).re

def Vanishes (x : Series v z) (d : ℕ) (a : TestingScale (windows v z)) : Prop :=
  ∀ k g, Tendsto (x.scaled d a k g) rareIteratedLimit (𝓝 0)

namespace Aligned

variable (b : x.Aligned d a) (hr : ∀ n, (v n).p.Origin W φ L B)
include b hr

theorem drift_bound (k : RareWeakPDETest) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ p in rareIteratedLimit, ‖x.drift d a k p‖ ≤ K := by
  let D := Medium.ceiling a.α (10*q.setup.δ)
  have hD : 0 ≤ D := Medium.ceiling_nonneg b.pos (mul_pos (by norm_num) q.setup.pos)
  refine ⟨D*‖k.asLp‖ + ‖k.asLp‖,by positivity,?_⟩
  filter_upwards [b.size hr] with p hp
  rw [drift,← x.distorted_test]
  exact (norm_sub_le _ _).trans (add_le_add ((x.distorted d a false p).le_of_opNorm_le hp _)
    ((a.contract _ _).trans ((windows v z p.2).lift_norm _)))

theorem weak_drift (hs : x.Vanishes d a) (k g : RareWeakPDETest) :
    Tendsto (fun p => ⟪x.drift d a k p,(windows v z p.2).view.adjoint g.asLp⟫_ℝ)
      rareIteratedLimit (𝓝 0) := by
  obtain ⟨K,hK,hb⟩ := b.drift_bound hr k
  let E := TestingScale.energy g
  have ht := ((a.small.mul_const E).const_mul (4+a.α)).const_mul K
  rw [zero_mul,mul_zero,mul_zero] at ht
  apply (hs k g).congr_dist
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg)
    ((hb.and (iterated_second.eventually (a.ready g))).mono ?_) ht
  intro p h
  obtain ⟨h₀,u,hu,_,_,hD⟩ := h
  obtain ⟨G,hG,hk,_⟩ := (hr p.2).reference ((v p.2).j-(d+p.1))
  let r := (x.track p.2).medium (d+p.1)
  have hl := r.displacement b.pos.le hG (hk.trans (matrixKinetic_eq_heat hG)) (a.test k p) u
  have ha := b.pos
  have he : a.test g p = terminalSmoothing a.α ((x.track p.2).level (d+p.1)).s
      b.pos.le r.step.pos u := by
    rw [hu]
    unfold TestingScale.test TestingScale.S
    congr 1
    exact (by
      have hh {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : s = t) :
          terminalSmoothing a.α s b.pos.le hs = terminalSmoothing a.α t b.pos.le ht := by
        subst s
        rfl
      exact hh _ _ (b.time p))
  rw [dist_comm,dist_eq_norm,scaled,he,b.time,← hu]
  refine hl.trans (mul_le_mul h₀ (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (mul_nonneg (by positivity) (mul_nonneg r.step.pos.le (norm_nonneg _))) hK)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hD (div_pos r.step.pos
    (windows v z p.2).pos).le)
  rw [← mul_assoc,div_mul_cancel₀ _ (windows v z p.2).pos.ne']

theorem loss_zero (hs : x.Vanishes d a)
    (hj : Tendsto (fun n => (v n).j) atTop atTop) (hg : Matrices v)
    (f : EuclideanRealL2) (k : RareWeakPDETest) :
    Tendsto (x.loss d f a false k) rareIteratedLimit (𝓝 0) := by
  have ht : ∃ σ : ℝ, 0 < σ ∧ Tendsto
      (fun n => ((x.track n).level d).s/(v n).time) atTop (𝓝 σ) := by
    cases d with
    | zero => exact ⟨1,zero_lt_one,x.current⟩
    | succ i => exact ⟨x.scale i,x.positive i,x.ratio hj i⟩
  obtain ⟨σ,hσ,hτ⟩ := ht
  obtain ⟨K,hK,hb⟩ := b.drift_bound hr k
  let G := rareEuclideanCorrection hσ (x.R d f)
  let Y (p : ℕ × ℕ) := (windows v z p.2).view.adjoint f -
    ((v p.2).time:ℂ) • (x.track p.2).l d f
  have hc := (x.compact hr hg a d f (fun n => ((x.track n).level d).stage.pos)
    hσ hτ).comp iterated_second
  have hy : Tendsto (fun p => Y p-(windows v z p.2).view.adjoint (f-G))
      rareIteratedLimit (𝓝 0) := by
    have ht := hc.neg
    rw [neg_zero] at ht
    refine ht.congr' (.of_forall fun p => ?_)
    dsimp only [Function.comp_def,Y,G,Track.l]
    rw [map_sub,sub_sub_sub_cancel_left,Complex.coe_smul,neg_sub]
  exact (weak_pair hK hb (b.weak_drift hr hs k) hy).congr' (.of_forall fun p =>
    real_pair (x.drift d a k p) (Y p))

end Aligned
end Series
end Critical.Shield.Alarm

