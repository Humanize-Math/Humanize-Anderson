import Critical.ScoreEscape

noncomputable section
namespace Critical.Shield.Alarm.Selection
open FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped ENNReal FixedMass ComplexConjugate InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
set_option maxHeartbeats 1200000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {ω : Space Ω} {α : ℝ}

namespace Spot
variable {χ : ℕ → UnitTorusMollifier}
variable {a : ∀ n, Spot W (χ n) q L B} {J H D : ℝ} {hb : 0 ≤ D} {d : Direct.List}

theorem varying_period (hl : Tendsto (fun n => (a n).v.p.i.length) atTop atTop) :
    Tendsto (fun n => (a n).w.L) atTop atTop := by
  have hh := Real.tendsto_exp_atTop.comp
    (hl.const_mul_atTop (show 0 < β/2 by exact half_pos q.setup.beta))
  exact tendsto_atTop_mono (fun n => by
    change Real.exp (β / 2 * (a n).v.p.i.length) ≤ (a n).v.radius⁻¹
    rw [le_inv_comm₀ (Real.exp_pos _) (a n).v.radius_pos,← Real.exp_neg]
    exact (a n).v.width (a n).h.high) hh

def varying_history (hj : Tendsto (fun n => (a n).v.j) atTop atTop) {γ : ℝ}
    (hg : 0 < γ) (hγ : Tendsto (fun n => (a n).v.phase) atTop (𝓝 γ)) :
    History (fun n => (a n).w) (10*q.setup.δ) where
  level i n := (a n).earlier i
  time i := γ/(1+q.setup.g)^i
  positive i := div_pos hg (pow_pos (add_pos zero_lt_one q.setup.ratio) i)
  vanishes := tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt
    (show 1 < 1+q.setup.g by linarith only [q.setup.ratio]))
  ratio i := (hγ.div_const _).congr' ((hj.eventually (eventually_ge_atTop (i+1))).mono
    (fun n hn => ((a n).time i hn).symm))


structure VaryReadings (a : ∀ n, Spot W (χ n) q L B) (J : ℝ) where
  γ : ℝ
  delay : 0 < γ
  phase : Tendsto (fun n => (a n).v.phase) atTop (𝓝 γ)
  l : Direct.List
  α : ℝ
  pos : 0 < α
  c : ℝ
  nonnegative : 0 ≤ c
  upper : c ≤ J
  marked : ∀ i, Tendsto (fun p : ℕ × ℕ => (a p.2).marks pos (l.probe i).asLp p.1)
    rareIteratedLimit (𝓝 (c*‖(l.probe i).asLp‖^2))
  light : ∀ i, ∀ ε : ℝ, 0 < ε → ∀ᶠ p in rareIteratedLimit,
    (a p.2).observation pos (l.probe i).asLp p.1 ≤ ε


variable {p : ∀ n, Ray (a n).w (4/3*(10*q.setup.δ))} {e : EuclideanRealL2}

theorem VaryReadings.norm (r : VaryReadings a J) (h : Rays p e)
    (hj : Tendsto (fun n => (a n).v.j) atTop atTop) : 1 ≤ J*‖e‖^2 := by
  let x := varying_history (a := a) hj r.delay r.phase
  have hm (i) : x.Marks r.pos.le (r.l.probe i).asLp r.c := by
    unfold History.Marks
    refine (r.marked i).congr' (.of_forall fun l => ?_)
    exact (actual_mark (a l.2).h (a l.2).path (l.1+1) r.pos _).symm
  have hl (i) : x.Light r.pos.le (r.l.probe i).asLp := by
    intro ε hε
    filter_upwards [r.light i ε hε] with l he
    exact (actual_cost (a l.2).h (a l.2).path (l.1+1) r.pos _).le.trans he
  have he := History.recover (x := x) h (mul_pos (by norm_num) q.setup.pos)
    r.l r.pos.le r.nonnegative hm hl
  exact he.symm.le.trans (mul_le_mul_of_nonneg_right r.upper (sq_nonneg _))

theorem varying_both (h : Rays p e) (hJ : 1 ≤ J)
    (hr : Tendsto (fun n => (a n).v.j) atTop atTop → Nonempty (VaryReadings a J)) :
    1 ≤ J*‖e‖^2 := by
  by_cases hk : ∃ k : ℕ, ∃ᶠ n in atTop, (a n).v.j ≤ k
  · obtain ⟨k,hk⟩ := hk
    obtain ⟨ρ,hρ,hk⟩ := extraction_of_frequently_atTop hk
    have hu := (h.sub hρ).unit (.of_forall fun n => (a (ρ n)).microscopic (hk n) (p (ρ n)))
    rw [hu,one_pow,mul_one]; exact hJ
  · have hj : Tendsto (fun n => (a n).v.j) atTop atTop := by
      refine tendsto_atTop.mpr fun k => ?_
      filter_upwards [not_frequently.mp (fun h => hk ⟨k,h⟩)] with n hn
      exact (lt_of_not_ge hn).le
    exact (Classical.choice (hr hj)).norm h hj


def VaryTests (a : ∀ n, Spot W (χ n) q L B) (J : ℝ) : Prop :=
  ∀ r : ℕ → ℕ, StrictMono r → Tendsto (fun n => (a (r n)).v.j) atTop atTop →
    ∃ t : ℕ → ℕ, StrictMono t ∧ Nonempty (VaryReadings (χ := χ ∘ r ∘ t) (fun n => a (r (t n))) J)

theorem varying_escape (hJ : 1 ≤ J) (hH : 0 ≤ H) (hδ : J*(8*(10*q.setup.δ)*(2*H+1)) < 1)
    (hl : Tendsto (fun n => (a n).v.p.i.length) atTop atTop)
    (hg : ∀ n, (a n).CloseMatrix)
    (hw : ∀ n, (a n).m.width.B ≤ D ∧ (a n).w.width ≤ (a n).w.radius)
    (he : expanding hb d (fun n => (a n).w))
    (hr : VaryTests a J) (hf : ∀ n, (a n).silent H) : False := by
  choose p hp hu using fun n => (a n).get_ray (hf n)
  have ht (n : ℕ) : (a n).w.width ≤ D * Real.sqrt (a n).w.t :=
    mul_le_mul_of_nonneg_right (hw n).1 (Real.sqrt_nonneg _)
  have hx : Defeat (b := fun n => (a n).w) hb d p H :=
    ⟨mul_pos (by norm_num) q.setup.pos,ht,fun n => (hw n).2,fun _ => rfl,
      fun n => (a n).gap,hu,he⟩
  choose G hG h using hg
  have hc : Tendsto G atTop (𝓝 1) := by
    have hh : Tendsto (fun n => 1/Real.sqrt (a n).v.p.i.length) atTop (𝓝 0) := by
      simpa only [Pi.inv_apply,Real.sqrt_inv,Real.sqrt_zero,one_div] using hl.inv_tendsto_atTop.sqrt
    change Tendsto (fun n i j => G n i j) atTop (𝓝 fun i j => (1:KineticMatrix) i j)
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun n => norm_nonneg _) (fun n => by
      rw [Real.norm_eq_abs]
      exact (h n).1 i j) hh
  obtain ⟨ρ,e,hρ,hp'⟩ := extract_rays (p := p) (varying_period hl) ht hG hc (fun n => (h n).2) hp
  refine (hx.sub hρ).exclude hp' ?_ (zero_le_one.trans hJ) hH hδ
  by_cases hj : Tendsto (fun n => (a (ρ n)).v.j) atTop atTop
  · obtain ⟨t,ht,⟨b⟩⟩ := hr ρ hρ hj
    exact b.norm (hp'.sub ht) (hj.comp ht.tendsto_atTop)
  exact varying_both (χ := χ ∘ ρ) (a := fun n => a (ρ n)) (p := fun n => p (ρ n)) hp' hJ (fun h => (hj h).elim)

end Spot
end Critical.Shield.Alarm.Selection
