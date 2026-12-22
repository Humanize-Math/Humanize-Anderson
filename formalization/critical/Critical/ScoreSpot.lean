import Critical.ScoreTrack

/-! A sequence of observations is allowed to change the finite family
at every index. Physical parameters other than the plan can vary too. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped ENNReal FixedMass ComplexConjugate InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
set_option maxHeartbeats 420000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {ω : Space Ω} {α : ℝ}

structure Spot (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (q : Seed.Plan β) (L B : ℝ) where
  m : Method q.setup
  scope : Course (Space Ω) m → Prop
  v : Visit (law P : Measure (Space Ω)) scope
  h : v.p.Origin W φ L B
  ω : Space Ω

namespace Spot
variable (z : Spot W φ q L B)

def w := z.v.site.window z.ω

def path := Classical.choice (track z.h z.ω)

theorem gap : Screen.Lower z.w.a (Screen.form z.w.A) z.w.t (10*q.setup.δ) :=
  z.path.now.lower

def silent (H : ℝ) : Prop :=
  ∃ y : UnitTorus, dist y z.w.z ≤ Real.sqrt z.w.t ∧
    Screen.rayleigh z.w.a (Screen.form z.w.A) z.w.t (testing z.w.width y) ≤
      7*(10*q.setup.δ) ∧ scoreAt z.w y ≤ 2*H

theorem get_ray {H : ℝ} (h : z.silent H) :
    ∃ r : Ray z.w (4/3*(10*q.setup.δ)), unitTorusL2Conjugation r.low.u = r.low.u ∧
      scoreAt z.w r.y ≤ 2*H := by
  obtain ⟨y,hy,h₀,h₁⟩ := h
  have hw : 0 < z.w.width := mul_pos
    (lt_of_lt_of_le (by norm_num) z.m.width.wide) (Real.sqrt_pos.mpr z.w.pos)
  obtain ⟨p,hp⟩ := real_low hw (mul_pos (by norm_num) q.setup.pos)
    (z.h.reflects z.v.j z.ω z.w.pos) h₀
  exact ⟨⟨y,hy.trans (by linarith only [Real.sqrt_nonneg z.w.t]),p⟩,hp,h₁⟩

theorem microscopic {k : ℕ} (hj : z.v.j ≤ k) (p : Ray z.w (4/3*(10*q.setup.δ))) :
    z.w.t * free_energy p.low.u ≤
      4/3*(6*(4/3*(10*q.setup.δ))+(1+q.setup.g)^(k+1)*q.setup.potential) :=
  kinetic_bound p _ z.ω rfl (z.h.principal z.v.j)
    (z.h.bounded_steps _ z.v.inside k hj _)

def earlier (j : ℕ) := actual z.h z.path (j+1)

theorem time (j : ℕ) (hj : j+1 ≤ z.v.j) :
    (z.earlier j).ratio = z.v.phase/(1+q.setup.g)^j := by
  rw [earlier,actual_ratio]
  exact z.v.past_time j hj

def marks (ha : 0 < α) (f : EuclideanRealL2) (j : ℕ) :=
  z.v.markedAt (j+1) ha f z.ω

def observation (ha : 0 < α) (f : EuclideanRealL2) (j : ℕ) :=
  (z.v.stamp (j+1)/z.v.time) * ⟪z.v.observedAt (j+1) ha z.ω f,f⟫_ℝ

variable {a : ℕ → Spot W φ q L B}

theorem period (hl : Tendsto (fun n => (a n).v.p.i.length) atTop atTop) :
    Tendsto (fun n => (a n).w.L) atTop atTop := by
  have hh := Real.tendsto_exp_atTop.comp
    (hl.const_mul_atTop (show 0 < β/2 by exact half_pos q.setup.beta))
  exact tendsto_atTop_mono (fun n => by
    change Real.exp (β / 2 * (a n).v.p.i.length) ≤ (a n).v.radius⁻¹
    rw [le_inv_comm₀ (Real.exp_pos _) (a n).v.radius_pos,← Real.exp_neg]
    exact (a n).v.width (a n).h.high) hh

def history (hj : Tendsto (fun n => (a n).v.j) atTop atTop) {γ : ℝ}
    (hg : 0 < γ) (hγ : Tendsto (fun n => (a n).v.phase) atTop (𝓝 γ)) :
    History (fun n => (a n).w) (10*q.setup.δ) where
  level i n := (a n).earlier i
  time i := γ/(1+q.setup.g)^i
  positive i := div_pos hg (pow_pos (add_pos zero_lt_one q.setup.ratio) i)
  vanishes := tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt
    (show 1 < 1+q.setup.g by linarith only [q.setup.ratio]))
  ratio i := (hγ.div_const _).congr' ((hj.eventually (eventually_ge_atTop (i+1))).mono
    (fun n hn => ((a n).time i hn).symm))

end Spot
end Critical.Shield.Alarm.Selection

