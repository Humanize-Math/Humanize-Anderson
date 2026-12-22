import Critical.AlarmMaskCompensate
import Critical.AlarmMaskWeak

/-! The tested vector on the original torus. Its norm is uniformly
bounded at each fixed relative time, using the spectral gap and
two heat factors rather than a bound on the bare potential. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}


namespace Medium
variable {s α δ : ℝ} {a : RealAxis.HeatSymbol} {b : Kinetic}
    (p : Medium a b s δ) {G : KineticMatrix}

private theorem dual_graph (hs : 0 < s) (hg : matrixCube G (1/8))
    (hc : b.D = (matrixHeat G hg).D) (ha : 0 < α) (hu : s ≤ 1) (u : UnitTorusL2) :
    ∃ y : UnitTorusDomain, (y:UnitTorusL2) = terminalSmoothing α s ha.le hs u ∧
      s*‖diagonal a b s y‖ ≤ (2*(1+α⁻¹)+1)*‖u‖ := by
  obtain ⟨y,hy,hb⟩ := HalfMask.smoothed ha hs hu u
  have he : ‖b.D y‖ ≤ 2*‖bareDomainOperator 1 y‖ := by
    rw [hc]
    have h := anisotropy hg hg (by norm_num) y
    linarith only [norm_sub_norm_le ((matrixHeat G hg).D y) (bareDomainOperator 1 y),
      h,norm_nonneg (bareDomainOperator 1 y)]
  have hy' : ‖(y:UnitTorusL2)‖ ≤ ‖u‖ := by
    rw [hy]
    exact ((terminalSmoothing α s ha.le hs).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (torusFourierMultiplier_norm_le _ _ _))
  have h₀ : ‖Screen.corr a s y‖ ≤ s⁻¹ * ‖u‖ :=
    ((Screen.corr a s).le_of_opNorm_le (TestingScale.corr_size a hs) _).trans
      (mul_le_mul_of_nonneg_left hy' (inv_pos.mpr hs).le)
  refine ⟨y,hy,(mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add he h₀)) hs.le).trans ?_⟩
  rw [mul_add,← mul_assoc s _ ‖u‖,mul_inv_cancel₀ hs.ne']
  linarith only [hb]

theorem tested_norm (hg : matrixCube G (1/8)) (hc : b.D = (matrixHeat G hg).D)
    (hd : 0 < δ) (ha : 0 < α) (hu : s ≤ 1) (u : UnitTorusL2) :
    let S := terminalSmoothing α s ha.le p.step.pos
    s*‖S (p.effective (S u))‖ ≤
      ((ceiling α δ+1)*(2*(1+α⁻¹)+1))*‖u‖ := by
  intro S
  let T := S (p.effective (S u))
  have hs := p.step.pos
  have hd' := ceiling_nonneg ha hd
  rcases (norm_nonneg T).eq_or_lt with hz|hz
  · rw [show ‖S (p.effective (S u))‖ = 0 from hz.symm,mul_zero]
    positivity
  obtain ⟨y,hy,hy'⟩ := dual_graph (a := a) hs hg hc ha hu T
  have pair (x z : UnitTorusDomain) (f : UnitTorusL2) (hz : (z:UnitTorusL2) = S f) :
      ⟪S (p.effective x),f⟫_ℝ = ⟪p.state x-(x:UnitTorusL2),diagonal a b s z⟫_ℝ := by
    rw [real_pair,real_pair]
    unfold S at *
    rw [terminalSmoothing_inner_symmetric,← hz,p.symm_eff,p.formula]
  obtain ⟨x,hx,_⟩ := HalfMask.smoothed ha hs hu u
  have he := pair x y T hy
  rw [hx] at he
  change ⟪T,T⟫_ℝ = ⟪p.state (S u)-S u,diagonal a b s y⟫_ℝ at he
  have hS : ‖S u‖ ≤ ‖u‖ := (S.le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (torusFourierMultiplier_norm_le _ _ _))
  have h₀ : ‖p.state (S u)-S u‖ ≤ (ceiling α δ+1)*‖u‖ :=
    (norm_sub_le _ _).trans ((add_le_add (p.test_uniform hg hc hd ha hu u) hS).trans_eq (by ring))
  apply le_of_mul_le_mul_right _ hz
  change s*‖T‖*‖T‖ ≤ _
  rw [mul_assoc s,← sq,← real_inner_self_eq_norm_sq,he]
  refine (mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hs.le).trans ?_
  rw [mul_left_comm s]
  exact (mul_le_mul h₀ hy' (by positivity) (by positivity)).trans_eq (by ring)

end Medium

namespace Series
variable {x : Series v z} {a : TestingScale (windows v z)}

def vector (x : Series v z) (d : ℕ) (a : TestingScale (windows v z))
    (k : RareWeakPDETest) (p : ℕ × ℕ) : UnitTorusL2 :=
  (v p.2).time • (a.S p (((x.track p.2).medium (d+p.1)).effective (a.test k p)))

def seen (x : Series v z) (d : ℕ) (a : TestingScale (windows v z))
    (k : RareWeakPDETest) (p : ℕ × ℕ) : EuclideanRealL2 :=
  (windows v z p.2).view (x.vector d a k p)

namespace Aligned
variable (b : x.Aligned d a) (hr : ∀ n, (v n).p.Origin W φ L B)

include b in
theorem heat (p : ℕ × ℕ) :
    a.S p = terminalSmoothing a.α ((x.track p.2).level (d+p.1)).s
      b.pos.le ((x.track p.2).level (d+p.1)).stage.pos := by
  have hh {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : s = t) :
      terminalSmoothing a.α s b.pos.le hs = terminalSmoothing a.α t b.pos.le ht := by
    subst s
    rfl
  exact hh _ _ (b.time p)

include b hr in
theorem vector_bound (k : RareWeakPDETest)
    {j : ℕ} {σ : ℝ} (hs : 0 < σ)
    (ht : Tendsto (fun n => ((x.track n).level (d+j)).s/(v n).time) atTop (𝓝 σ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ‖x.vector d a k (j,n)‖ ≤ C := by
  let D := 10*q.setup.δ
  let C := (Medium.ceiling a.α D+1)*(2*(1+a.α⁻¹)+1)
  have hd : 0 < D := mul_pos (by norm_num) q.setup.pos
  have hD := Medium.ceiling_nonneg b.pos hd
  have ha := b.pos
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C*‖k.asLp‖/(σ/2),by positivity,?_⟩
  filter_upwards [ht.eventually (lt_mem_nhds (half_lt_self hs)),
    a.vanishing.eventually (gt_mem_nhds zero_lt_one)] with n hn hm
  let r := (x.track n).medium (d+j)
  obtain ⟨G,hG,hk,_⟩ := (hr n).reference ((v n).j-(d+j))
  let u := (windows v z n).view.adjoint k.asLp
  have ht' : 0 < (v n).time := (windows v z n).pos
  have hh := r.tested_norm hG (hk.trans (matrixKinetic_eq_heat hG)) hd b.pos
    (((x.track n).prior (d+j)).trans hm.le) u
  rw [le_div_iff₀ (half_pos hs),vector,TestingScale.test,b.heat,norm_smul,
    Real.norm_of_nonneg ht'.le,mul_right_comm]
  have hr' := (le_div_iff₀ ht').mp hn.le
  rw [mul_comm (v n).time]
  exact (mul_le_mul_of_nonneg_right hr' (norm_nonneg _)).trans (hh.trans
    (mul_le_mul_of_nonneg_left ((windows v z n).lift_norm _) hC))

end Aligned
end Series
end Critical.Shield.Alarm

