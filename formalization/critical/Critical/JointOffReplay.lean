import Critical.JointOffScreen

/-! Locality before integrating the first variable. The deterministic
estimate holds on the whole tape space, including tapes whose values
on a ball have been smoothly replaced by zero. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set
open scoped FixedMass Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 2200

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) {q : Seed.Plan β} (m : Method q.setup) (L B : ℝ)

structure Replay (p : Course (Space Ω) m) (k : ℕ) {t : ℝ} (ht : 0 < t)
    (V : Space Ω → UnitTorusOperator) (D E : ℝ) where
  T : Tape k → UnitTorusOperator
  measurable : ∀ f, Measurable (fun u => T u f)
  same : ∀ ω, V ω = T (m.data W φ p.i p.r k ω)
  shift : ∀ z u f, T (move z u) (torusTranslationIsometry z f) =
    torusTranslationIsometry z (T u f)
  margin : m.padding φ p.i p.r k ≤ D
  error : 0 ≤ E
  close : ∀ x y, ∀ u v : Tape k, (∀ l, ∀ a ∈ testing D x, (u l a).re = (v l a).re) →
    ‖physicalHeatSmoothedKernel ht (T u) (x,y) -
      physicalHeatSmoothedKernel ht (T v) (x,y)‖ ≤ E

def Ready (p : Course (Space Ω) m) {u : ℝ} (hu : 0 < u) (C : ℝ) : Prop :=
  ∀ (k : ℕ), k < p.r.k → ∀ {w : ℝ} (hw : 0 < w), p.r.t k ≤ w^2 → w^2 ≤ p.r.t (k+1) →
    ∀ (b : ∀ z, Stage p.a ((p.pre k).A z) (w^2) (10*q.setup.δ)),
    let U (z : Space Ω) := (p.pre k).V z
    let V (z : Space Ω) := -U z + U z * (b z).R * U z
    Nonempty (Replay W φ m p k (mul_pos hu (sq_pos_of_pos hw)) V
      (C*p.i.length*w) (w^2*p.i.length^(-60:ℝ)))

theorem ready {α : ℝ} (hα : 0 < α) (hmove : MovingProbes m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℝ in atTop, ∀ p : Course (Space Ω) m, p.Origin W φ L B →
      n = p.i.length → ∀ {u : ℝ} (hu : 0 < u), u ∈ Icc (α/2) (2*α) → Ready W φ m p hu C := by
  obtain ⟨A,S,hA,hS,h⟩ := kernel_estimates (half_pos hα) (2*α)
    (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
    (by unfold heatCost; positivity : 0 ≤ heatCost)
  let C := max (S+2+m.separation φ L B) (A*2^4*(2*(2*S+3))^4 + 1)
  have hc : 1 ≤ C := le_trans (le_add_of_nonneg_left (by positivity)) (le_max_right _ _)
  have hC := zero_le_one.trans hc
  refine ⟨C,hC,?_⟩
  filter_upwards [h,coarse_scales q.setup hα,eventually_ge_atTop (1:ℝ)] with n h hn' hn₀
  rintro _ ⟨N,i,c,x,G,hG,hn,r,fit,start,hp,hm,_,rfl⟩ he u hu hu'
  subst n
  intro j hj w hw hw₁ hw₂ b U V
  change j < r.k at hj
  change r.t j ≤ w^2 at hw₁
  change w^2 ≤ r.t (j+1) at hw₂
  have hw₃ : w ≤ Real.exp (-(β/2*i.length)) := by
    refine le_of_sq_le_sq ?_ (Real.exp_pos _).le
    rw [sq (Real.exp _),← Real.exp_add]
    exact (hw₂.trans (r.last _ hj)).trans
      (Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left start.high q.setup.beta.le]))
  obtain ⟨hw₄,hπ,hα',hpot⟩ := hn' hw hw₃
  obtain ⟨hw₅,hpot'⟩ := fine_scales start.hl start.hb start.low start.high start.bottom hpot hw
    ((r.first _ hj.le).trans hw₁)
  let d := matrixKinetic G hG
  let a := matrixHeat G hG
  obtain ⟨p,hp',hsize,hcost⟩ := snapshots i m r B c hn j hG fit start.good hp
    (base_clipped i B c d j start.hl start.hb hm) hj hw hw₁ hw₂
  have hs : ∀ t, Travels (p t).U w := by
    intro t y R f hf
    rw [hp' t]
    exact propagate i m r B c d a hn j hw.le hj (Real.sqrt_le_iff.mpr ⟨hw.le,hw₁⟩) t hf
  have hm' : ∀ f, Measurable (fun t => (p t).effective f) :=
    snapshot_measurable (m.startAt i r B c d a hn j j) p (m.base_ref i r B c d a hn j j) hp'
  have hlow : α/2*w^2 ≤ u*w^2 := mul_le_mul_of_nonneg_right hu'.1 (sq_nonneg _)
  have hhigh : u*w^2 ≤ 2*α*w^2 := mul_le_mul_of_nonneg_right hu'.2 (sq_nonneg _)
  have hsmall : 2*(u*w^2) ≤ 1 := by linarith only [hhigh,hα']
  have hn₁ : 1 ≤ (⌊i.length⌋₊:ℝ) := by
    have hp' : (0:ℕ) < ⌊i.length⌋₊ := by exact_mod_cast hn
    exact_mod_cast (show (1:ℕ) ≤ ⌊i.length⌋₊ from hp')
  have hn₂ := Nat.floor_le i.length_pos.le
  let F := footprint m r ⌊i.length⌋₊ S w j
  have hcell := h hw hw₅ hw₄ hπ (mul_pos hu (sq_pos_of_pos hw)) hlow hhigh hsmall
    hG p hcost hs (fun t => (hsize t).trans hpot') hm' F (by
      intro z t t' htt y hy f hf
      rw [hp' t,hp' t']
      exact agreement i m r B c d a hn j hn₁ j
        (fun l z' hz => htt l z' (within_footprint hn₁ hj hw hy hz)) f hf)
  have hmatch (z : Space Ω) : V z = (p (m.data W φ i r j z)).effective :=
    snapshot_match i m r B c hn j W φ p hp' z (b z)
  have hreach : F + w + m.padding φ i r j ≤ C*i.length*w :=
    reach_bound start.hl start.hb hn₁ hn₂ hj hw hw₁ (le_max_left _ _)
  have hf : 0 ≤ F := by
    have := m.cellRadius_pos r hn j
    have := i.length_pos
    unfold F footprint
    positivity
  have hD : 0 ≤ m.padding φ i r j :=
    (mul_nonneg i.positive.le φ.radius_nonneg).trans (le_max_left _ _)
  have he : F ≤ C*i.length*w := by linarith only [hreach,hD,hw]
  refine ⟨⟨fun u => (p u).effective,hm',hmatch,?_,by
    change m.padding φ i r j ≤ C*i.length*w
    linarith only [hf,hreach,hw],hcell.small,?_⟩⟩
  · intro z t f
    refine Medium.shift (p := p t) (q := p (move z t)) (transport_matrix hG z) ?_ f
    intro g
    rw [hp',hp']
    exact (hmove.replay r a hn j i B c d z t (transport_matrix hG z) j).1 g
  · intro z y t t' htt
    exact hcell.interior z t t' (fun l a ha => htt l a (Metric.closedBall_subset_closedBall he ha))
      z (Metric.mem_closedBall_self (by positivity)) y

end Critical.Shield.Alarm.OffBall

