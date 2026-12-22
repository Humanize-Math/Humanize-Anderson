import Critical.ClockProfileConnected

/-! Normalization of the length and heat scales for the three-contraction criterion. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology ShortTest ShortAt Set
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 260000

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


open TwoLoop.Physical TwoLoop.Return.Difference
variable {r : b.Retained} {j : ℕ} {t : ℝ}



variable {N c : ℝ}

theorem early_time (hβ : 0 < β) :
    ∀ᶠ N in atTop, ∀ {c : ℝ}, N = c^16 → Real.exp (-2*β*N) ≤ 1/c^48 := by
  have he := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3:ℝ) (2*β) (by positivity)
  filter_upwards [he.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)),
    eventually_gt_atTop (0:ℝ)] with N h hN
  intro c hc
  rw [show c^48 = N^3 by rw [hc,← pow_mul],le_div_iff₀ (by positivity),mul_comm]
  change N^(3:ℝ)*Real.exp (-(2*β)*N) < 1 at h
  rw [show (3:ℝ) = ↑(3:ℕ) by norm_num,Real.rpow_natCast] at h
  simp only [neg_mul] at h ⊢
  exact h.le

theorem bounded_time (he : Real.exp (-2*β*N) ≤ 1/c^48) (hn : N ≤ b.p.N) (hj : j ≤ r.k)
    (ht : t ∈ Icc (r.logRadius j) (r.logRadius (j+1))) :
    radiusTime t ≤ 1/c^48 := by
  have hu := (OffBall.Source.interval m r hj ht).2.trans
    (b.p.r.increasing (Nat.succ_le_of_lt ((hj.trans r.prior).trans_lt b.inside)) le_rfl)
  rw [b.p.r.stop] at hu
  exact hu.trans ((Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left hn (by linarith only [q.setup.beta] : -2*β ≤ 0))).trans he)

theorem PeelControl.directional_length (h : PeelControl W φ q m L B J rates e) (d : Family m) :
    ∀ᶠ N in atTop, ∃ c : ℝ, 1000000 ≤ c ∧ N = c^16 ∧ Real.exp (-2*β*N) ≤ 1/c^48 ∧
      ∀ b : Visit (law P : Measure (Space Ω)) scope,
        N ≤ b.p.i.length → ObservedRecord W φ q m L B J rates b.p b.j →
        ∀ r : b.Retained, ∀ j ≤ r.k, ∀ t ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
          ∀ i l, |M r j 0 t - M r j (direction i l) t| ≤ 1/c^12 := by
  have hh := tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/16)
  filter_upwards [hh.eventually (h.directional (scope:=scope) d),
    hh.eventually (eventually_ge_atTop (1000000:ℝ)),early_time q.setup.beta,
    eventually_gt_atTop (0:ℝ)] with N ha hc he hn
  have heq : N = (N^(1/16:ℝ))^16 := by
    rw [← Real.rpow_mul_natCast hn.le]
    norm_num
  exact ⟨_,hc,heq,he heq,fun b hb => ha b (heq.ge.trans hb)⟩

end Critical.Shield.Method
