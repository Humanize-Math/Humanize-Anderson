import Critical.MeterJumpGain

/-! Compare arbitrary faces at a single time, including consecutive
degenerate arcs. Only the linear upper bound on mesh size is needed. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology ShortTest ShortAt Set
open scoped FixedMass NNReal InnerProductSpace
local instance meterFaceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 400000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}


open Alarm.Mass Alarm.Mass.Force
open OffBall.Source.Scan

variable {scope : Course (Space Ω) m → Prop}


variable {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
local notation "μ₀" => (law P : Measure (Space Ω))


open TwoLoop.Physical.Projection
variable {b : Visit (law P : Measure (Space Ω)) scope}


open TwoLoop.Physical

theorem equal_time_cost {f : ℕ → ℝ → ℝ} {t : ℕ → ℝ} {c x : ℝ} {k i j : ℕ}
    (ht : ∀ a ≤ k, t a ≤ t (a+1)) (hc : 0 ≤ c)
    (hf : ∀ a < k, |f (a+1) (t (a+1))-f a (t (a+1))| ≤ c)
    (hi : i ≤ k) (hj : j ≤ k) (hx : x ∈ Icc (t i) (t (i+1)))
    (hy : x ∈ Icc (t j) (t (j+1))) :
    |f j x-f i x| ≤ k*c := by
  have aux {a l : ℕ} (h : a ≤ l) (hl : l ≤ k) (ha : x ≤ t (a+1)) (he : t l ≤ x) :
      |f l x-f a x| ≤ l*c := by
    induction h with
    | refl => rw [sub_self,abs_zero]; positivity
    | @step l h ih =>
      have h₀ : t (a+1) ≤ t (l+1) := by
        clear ih he
        induction h with
        | refl => exact le_rfl
        | @step b _ ih => exact (ih (by omega)).trans (ht (b+1) (by omega))
      have hy' := (ha.trans h₀).antisymm he
      have hh := hf l hl
      rw [← hy'] at hh
      refine (abs_sub_le _ (f l x) _).trans ?_
      rw [Nat.cast_succ,add_mul,one_mul,add_comm _ c]
      exact add_le_add hh (ih (by omega) ((ht l (by omega)).trans he))
  rcases le_total i j with hu | hu
  · exact (aux hu hj hx.2 hy.1).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hc)
  rw [abs_sub_comm]
  exact (aux hu hi hy.2 hx.1).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hc)

theorem linear_exp_discount {c : ℝ} (hc : 0 < c) (K : ℝ) :
    ∀ᶠ n : ℝ in atTop, K*n*Real.exp (-(c*n)) ≤ Real.exp (-(c/2*n)) := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1:ℝ) (c/2)
    (by positivity)).const_mul K
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (ge_mem_nhds zero_lt_one)] with n hn
  simp only [Real.rpow_one,← mul_assoc] at hn
  rw [show -(c*n) = -(c/2)*n + -(c/2*n) by ring,Real.exp_add,← mul_assoc]
  exact mul_le_of_le_one_left (Real.exp_pos _).le hn

theorem PeelControl.face_gain (h : PeelControl W φ q m L B J rates e) (d : Family m) :
    ∃ c : ℝ, 0 < c ∧
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      N ≤ b.p.i.length → ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ r : b.Retained, ∀ i ≤ r.k, ∀ j ≤ r.k, ∀ x ∈ Icc (r.logRadius i) (r.logRadius (i+1)),
        x ∈ Icc (r.logRadius j) (r.logRadius (j+1)) →
        |r.profile j x - r.profile i x| ≤ Real.exp (-(c*N)) ∧
        ∀ u l, |TwoLoop.Physical.diff (fun k => M r j k x) u l -
          TwoLoop.Physical.diff (fun k => M r i k x) u l| ≤ Real.exp (-(c*N)) := by
  obtain ⟨c,hc,hs⟩ := h.jump_gain (scope:=scope) d
  obtain ⟨T,ht⟩ := eventually_atTop.mp (hs.and (linear_exp_discount hc q.setup.loss.K))
  refine ⟨c/2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop T] with N hn
  intro b hb hh r i hi j hj x hx hy
  obtain ⟨hg,he⟩ := ht _ (hn.trans hb)
  have hk : (r.k:ℝ) ≤ q.setup.loss.K*b.p.i.length :=
    (Nat.cast_le.mpr (r.prior.trans b.inside.le)).trans
      (b.p.r.count.trans (mul_le_mul_of_nonneg_left hh.1.origin.start.low q.setup.loss.pos.le))
  have he' := ((mul_le_mul_of_nonneg_right hk (Real.exp_pos _).le).trans he).trans
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hb (half_pos hc).le)))
  have ha (a) (ha : a < r.k) := hg b rfl hh r a ha
  have hf {f : ℕ → ℝ → ℝ}
      (hv : ∀ a < r.k, |f (a+1) (r.logRadius (a+1))-f a (r.logRadius (a+1))| ≤
        Real.exp (-(c*b.p.i.length))) : |f j x-f i x| ≤ Real.exp (-(c/2*N)) :=
    (equal_time_cost r.ordered (Real.exp_pos _).le hv hi hj hx hy).trans he'
  exact ⟨hf (f:=r.profile) (fun a h => (ha a h).1),fun u l =>
    hf (f:=fun a t => TwoLoop.Physical.diff (fun k => M r a k t) u l) (fun a h => (ha a h).2 u l)⟩

end Critical.Shield.Method
