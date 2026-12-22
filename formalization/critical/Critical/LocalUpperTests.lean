import Critical.LocalUpperBound
import Critical.LocalUpperCorrection
import Critical.LocalUpperPlan
import Critical.LocalUpperSwitch

/-! The two actual tests on the tape of physical and auxiliary fields.
A bound for earlier masks on a smaller agreement region gives quantitative
control of both tests. No comparison of auxiliary fields after the
current layer is involved. -/

noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 730000

open Cascade
namespace Method
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff)
  {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)
  (B c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n) (j : ℕ)

structure Trials (δ K C b : ℝ) : Prop where
  gap : ∀ k ≤ j, ∀ u : Tape j, Screen.Lower a
    (Screen.form ((m.startAt i r B c d a hn j k).A u)) (r.t (k+1)) δ
  norm : ∀ k ≤ j, ∀ y l, ‖(m.probes (Real.sqrt (r.t (k+1)))).p l y‖ ≤ K
  compression : ∀ k ≤ j, ∀ (u : Tape j) (y : UnitTorus) (R : ℝ),
    let t := r.t (k+1)
    let w := Real.sqrt t
    let H := m.C*n*w
    ∀ l, ∀ f : RealAxis.HeatSymbol, Allowed s a f → Local.Ritz f ((m.startAt i r B c d a hn j k).A u) t (C*Cascade.weight b (R/w))
      (testing (min R H) y) (testing H y) ((m.probes w).p l y)

def fee (K δ : ℝ) := 1 + 4*K^2/δ^2

theorem fee_pos (K δ : ℝ) : 0 < fee K δ := by unfold fee; positivity

def matchOn (u v : Tape j) (x : UnitTorus) (R : ℝ) : Prop :=
  ∀ k, ∀ y ∈ testing R x, (u k y).re = (v k y).re

variable {j i B c d a hn r m} {u v : Tape j} {x : UnitTorus} {R : ℝ}

theorem matchOn.shrink (h : matchOn j u v x R) {y : UnitTorus} {ρ : ℝ}
    (hy : dist y x + ρ ≤ R) : matchOn j u v y ρ := by
  intro l z hz
  change dist z y ≤ ρ at hz
  exact h l z (show dist z x ≤ R by linarith only [dist_triangle z y x,hz,hy])

theorem matchOn.base (h : matchOn j u v x R) (i : Cutoff) (B c : ℝ) (d : Kinetic) :
    AgreeOn ((base i B c d j).A u) ((base i B c d j).A v) x R := by
  intro f hf
  let V (t : Tape j) := clampedPotential B i.strength i.ε (t 0) -
    ContinuousMap.const UnitTorus ((c-1:ℝ):ℂ)
  have he : torusMultiplication (V u) (f:UnitTorusL2) =
      torusMultiplication (V v) (f:UnitTorusL2) := by
    apply Lp.ext
    filter_upwards [hf,torusMultiplication_coe (V u) (f:UnitTorusL2),
      torusMultiplication_coe (V v) (f:UnitTorusL2)] with z hz hu hv
    rw [hu,hv]
    by_cases h₀ : z ∈ testing R x
    · simp only [V,ContinuousMap.sub_apply,clampedPotential,ContinuousMap.coe_mk,h 0 z h₀]
    · rw [hz h₀,mul_zero,mul_zero]
  change (⟪d.D f + -torusMultiplication (V u) f,(f:UnitTorusL2)⟫_ℂ).re =
    (⟪d.D f + -torusMultiplication (V v) f,(f:UnitTorusL2)⟫_ℂ).re
  rw [he]


variable {K δ C b E L : ℝ} {k : ℕ}

def amount (i : Cutoff) (m : Method s) (r : Mesh s N τ)
    (B c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n) (j k : ℕ) :=
  ((m.replay r a j n).paint r hn (base i B c d j)).m k

def Compared (i : Cutoff) (m : Method s) (r : Mesh s N τ)
    (B c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n) (j k : ℕ)
    (u v : Tape j) (y : UnitTorus) (E : ℝ) : Prop :=
  let t := r.t (k+1)
  let w := Real.sqrt t
  let z := m.startAt i r B c d a hn j k
  let p := m.probes w
  ∀ f : RealAxis.HeatSymbol, Allowed s a f →
  let g := fun l => Screen.rayleigh f (Screen.form (z.A l)) t (testing (m.width.B*w) y)
  |p.run z f t (m.C*n*w) u y - p.run z f t (m.C*n*w) v y| ≤ E ∧
    |g u - g v| ≤ E

theorem Trials.test (h : m.Trials i r B c d a hn j δ K C b) (hd : 0 < δ)
    (hC : 0 < C) (hk : k ≤ j) {y : UnitTorus} {ρ : ℝ}
    (hw : m.width.B*Real.sqrt (r.t (k+1)) ≤ ρ) (he : 0 ≤ E)
    (hf : FormError ((m.startAt i r B c d a hn j k).A u)
      ((m.startAt i r B c d a hn j k).A v) (r.t (k+1)) E (testing ρ y)) :
    m.Compared i r B c d a hn j k u v y
      (C*Cascade.weight b (ρ/Real.sqrt (r.t (k+1))) + fee K δ*E) := by
  let w := Real.sqrt (r.t (k+1))
  let H := m.C*n*w
  have hm (r' : ℝ) (hr' : r' ≤ ρ) :
      FormError ((m.startAt i r B c d a hn j k).A u)
        ((m.startAt i r B c d a hn j k).A v) (r.t (k+1)) E (testing r' y) := by
    intro f hh
    exact hf f (hh.mono fun _ hz h₀ => hz (fun h₁ => h₀ (Metric.closedBall_subset_closedBall hr' h₁)))
  have hp := mul_nonneg hC.le (Cascade.weight_pos b (ρ/w)).le
  intro f hf'
  have hu := hf'.above.lower (r.pos _) (h.gap k hk u)
  have hv := hf'.above.lower (r.pos _) (h.gap k hk v)
  have hh := (hm (min ρ H) (min_le_left _ _)).score_compression (m.probes w)
    (m.startAt i r B c d a hn j k) (r.pos _) hd he hp (min_le_right _ _)
    hu hv (h.norm k hk y) (fun l => h.compression k hk u y ρ l f hf')
    (fun l => h.compression k hk v y ρ l f hf')
  have hl := (hm _ hw).rayleigh f (r.pos _) he hu hv
  have h₁ : 4*E*K^2/δ^2 ≤ fee K δ*E := by
    unfold fee
    linear_combination he
  have h₂ : E ≤ fee K δ*E :=
    le_mul_of_one_le_left he (le_add_of_nonneg_right (by positivity))
  exact ⟨hh.trans (add_le_add le_rfl h₁),hl.trans (h₂.trans (le_add_of_nonneg_left hp))⟩

theorem Trials.response (h : m.Trials i r B c d a hn j δ K C b) (hd : 0 < δ)
    (hC : 0 < C) (hk : k ≤ j) (hj : j < r.k)
    (p : Plan s m.width.B L (fee K δ) C b 0)
    (hx : matchOn j u v x R) (hr : 0 < R) (hR : p.A ≤ R / Real.sqrt (r.t (k+1)))
    (he : 0 ≤ E) (hs : Cascade.debt r 1 p.c (p.q*R) k ≤ E)
    (hm : ∀ l < k, ∀ z, matchOn j u v z (p.q*R) →
      |m.amount i r B c d a hn j l u z - m.amount i r B c d a hn j l v z| ≤
        Cascade.weight p.c (p.q*R/Real.sqrt (r.t (l+1))))
    (y : UnitTorus) (hy : dist y x ≤ 2*Real.sqrt (r.t (k+1))) :
    m.Compared i r B c d a hn j k u v y
      (C*Cascade.weight (b*p.θ) (R/Real.sqrt (r.t (k+1))) + fee K δ*E) := by
  let w := Real.sqrt (r.t (k+1))
  have hw : 0 < w := Real.sqrt_pos.mpr (r.pos _)
  have hz : max 3 m.width.B * w ≤ p.θ*R := by
    have hh := ((le_max_left _ _).trans p.zone).trans (mul_le_mul_of_nonneg_left hR p.ht.le)
    rw [← mul_div_assoc] at hh
    exact (le_div_iff₀ hw).mp hh
  have hh : 3*w ≤ p.θ*R :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hw.le).trans hz
  have hh' : m.width.B*w ≤ p.θ*R :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hw.le).trans hz
  have space : 2*(p.θ*R)+p.q*R = R := by linear_combination R * p.split
  have hl := hx.shrink (y := y) (ρ := p.θ*R)
    (by change dist y x ≤ 2*w at hy
        linarith only [hh,hy,hw,space,mul_pos p.hq hr])
  have hg (l : ℕ) (hl : l < k) (z : UnitTorus) (hz : z ∈ testing (p.θ*R + Real.sqrt (r.t (l+1))) y) :
      |m.amount i r B c d a hn j l u z - m.amount i r B c d a hn j l v z| ≤
        1*Cascade.weight p.c (p.q*R/Real.sqrt (r.t (l+1))) := by
    rw [one_mul]
    apply hm l hl z
    apply hx.shrink
    have hv : Real.sqrt (r.t (l+1)) ≤ w :=
      Real.sqrt_le_sqrt (r.increasing (Nat.succ_le_succ hl.le) (Nat.succ_le_succ hk |>.trans hj))
    change dist z y ≤ p.θ*R + Real.sqrt (r.t (l+1)) at hz
    change dist y x ≤ 2*w at hy
    linarith only [dist_triangle z y x,hz,hy,hh,hv,space]
  have hsum := (m.replay r a j n).sum_error r hn (base i B c d j) k
    (r.pos (k+1)) (hl.base i B c d)
    (fun l => 1*Cascade.weight p.c (p.q*R/Real.sqrt (r.t (l+1))))
    (fun _ _ => mul_nonneg zero_le_one (Cascade.weight_pos _ _).le) hg
  rw [show Cascade.weight (b*p.θ) (R/Real.sqrt (r.t (k+1))) =
      Cascade.weight b (p.θ*R/Real.sqrt (r.t (k+1))) by unfold Cascade.weight; congr 1; ring]
  exact h.test hd hC hk hh' he
    (fun g hg => (hsum g hg).trans (mul_le_mul_of_nonneg_right hs (Screen.mass_nn _)))

end Method
end Critical.Shield
