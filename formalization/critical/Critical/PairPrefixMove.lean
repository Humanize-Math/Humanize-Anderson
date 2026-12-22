import Critical.ContactMeanFirst

/-! Move the second cumulant on any subinterval. Only the part up to
the evaluation time needs estimates on the differentiated slots. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Scan.Track
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open scoped FixedMass InnerProductSpace Topology
local instance pairPrefixMoveFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {n i j : ℕ} {a b c d x y u e K H z₁ γ : ℝ}
local notation "μ₀" => (law P : Measure (Space Ω))
local notation "N" => v.p.i.length

variable {r : Track v}

def clipTime (r : Track v) (j : ℕ) := Force.fixTime (r.logRadius j) (r.logRadius (j+1))

theorem partial_segment (r : Track v) (h : v.p.Origin W φ L B) (hj : j ≤ r.k) :
    Force.Segment (r.field j ∘ r.clipTime j) (r.velocity j ∘ r.clipTime j)
      (r.logRadius j) (r.logRadius (j+1)) := by
  obtain ⟨C,_,hb⟩ := r.bounded h hj
  have hc (z : Space Ω) : ContinuousOn (fun t => r.field j t z)
      (Icc (r.logRadius j) (r.logRadius (j+1))) :=
    fun _ hx => (r.flow h hj hx z).continuousWithinAt
  have he (z : Space Ω) : ContinuousOn (fun t => r.velocity j t z)
      (Icc (r.logRadius j) (r.logRadius (j+1))) :=
    ((hc z).mul (continuous_connector _).continuousOn).mul (hc z)
  have ho := r.ordered j hj
  refine ⟨Force.Windowed.of_interval ho _ (fun _ hx => r.measurable_field h.regular hj hx)
    hc ⟨C,fun t ht z => (hb t ht z).1⟩,
    Force.Windowed.of_interval ho _ (fun _ hx => r.measurable_velocity h.regular hj hx)
    he ⟨C,fun t ht z => (hb t ht z).2⟩,?_⟩
  intro t ht z
  rw [Function.comp_apply,clipTime,Force.fixTime_same (Ioo_subset_Icc_self ht)]
  apply ((r.flow h hj (Ioo_subset_Icc_self ht) z).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)).congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
  rw [Function.comp_apply,Force.fixTime_same hs]

theorem limited (r : Track v) (h : v.p.Origin W φ L B) (hj : j ≤ r.k)
    (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1))) :
    Force.Limited (fun _ : Fin 2 => r.field j x) := by
  obtain ⟨C,hC,hb⟩ := r.bounded h hj
  exact ⟨fun _ => r.measurable_field h.regular hj hx,C,hC,fun _ z => (hb x hx z).1⟩

structure Advance (r : Track v) (K e y : ℝ) : Prop where
  positive : 0 ≤ e
  motion : ∀ j ≤ r.k, ∀ x ∈ Icc (r.logRadius j) (r.logRadius (j+1)), x ≤ y →
    Force.Production μ₀ (r.field j x) (r.velocity j x) 2 x K
  insert : ∀ j < r.k, let x := r.logRadius (j+1)
    Force.rangeAt μ₀ (r.field (j+1) x) (r.field j x) 2 x ≤ e

theorem Advance.step (h : r.Advance K e u) (ho : v.p.Origin W φ L B) (hj : j ≤ r.k)
    (hx : r.logRadius j ≤ x) (hxy : x ≤ y) (hy : y ≤ r.logRadius (j+1)) (hu : y ≤ u) :
    Force.loadAt μ₀ (r.field j y) 2 y ≤ Force.loadAt μ₀ (r.field j x) 2 x + 2*K*(y-x) := by
  have he := r.partial_segment ho hj
  have hv := Force.PairHeat.displace (μ := μ₀) (K := K) he ⟨hx,hxy.trans hy⟩ hxy hy
  have h₀ : x ∈ Icc (r.logRadius j) (r.logRadius (j+1)) := ⟨hx,hxy.trans hy⟩
  have h₁ : y ∈ Icc (r.logRadius j) (r.logRadius (j+1)) := ⟨hx.trans hxy,hy⟩
  simp only [Function.comp_apply,clipTime,Force.fixTime_same h₀,Force.fixTime_same h₁] at hv
  have hs := r.limited ho hj h₀
  refine (Force.loadAt_tri (r.limited ho hj h₁) hs μ₀ y).trans ?_
  rw [add_comm _ (2*K*(y-x))]
  refine add_le_add (hv ?_) (hs.compare μ₀ hxy)
  intro t ht
  have ht' : t ∈ Icc (r.logRadius j) (r.logRadius (j+1)) := ⟨hx.trans ht.1,ht.2.trans hy⟩
  rw [Force.fixTime_same ht']
  exact h.motion j hj t ht' (ht.2.trans hu)

theorem Advance.joint (h : r.Advance K e u) (ho : v.p.Origin W φ L B) (hj : j < r.k) :
    let t := r.logRadius (j+1)
    Force.loadAt μ₀ (r.field (j+1) t) 2 t ≤ Force.loadAt μ₀ (r.field j t) 2 t + e := by
  intro t
  rw [add_comm _ e]
  exact (Force.loadAt_tri (r.limited ho hj (r.outgoing hj))
    (r.limited ho hj.le (r.incoming hj)) μ₀ t).trans (add_le_add (h.insert j hj) le_rfl)

theorem Advance.interval (h : r.Advance K e u) (ho : v.p.Origin W φ L B)
    (hij : i ≤ j) (hj : j ≤ r.k)
    (hx : x ∈ Icc (r.logRadius i) (r.logRadius (i+1)))
    (hy : y ∈ Icc (r.logRadius j) (r.logRadius (j+1))) (hxy : x ≤ y) (hu : y ≤ u) :
    Force.loadAt μ₀ (r.field j y) 2 y ≤
      Force.loadAt μ₀ (r.field i x) 2 x + 2*K*(y-x) + j*e := by
  induction hij generalizing y with
  | refl =>
    exact (h.step ho hj hx.1 hxy hy.2 hu).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) h.positive))
  | @step j hij ih =>
    have h₀ : x ≤ r.logRadius (j+1) := by
      exact hx.2.trans (Real.log_le_log (Real.sqrt_pos.mpr (v.p.r.pos _))
        (Real.sqrt_le_sqrt (v.p.r.increasing (Nat.succ_le_succ hij)
          ((hj.trans r.prior).trans v.inside.le))))
    have hi := ih (Nat.le_of_succ_le hj) (r.incoming hj) h₀ (hy.1.trans hu)
    have h₁ := h.joint ho hj
    have h₂ := h.step ho hj le_rfl hy.1 hy.2 hu
    rw [Nat.cast_succ]
    linarith only [hi,h₁,h₂]

end Critical.Shield.Alarm.OffBall.Source.Scan.Track
