import Critical.JointScanWindow
import FixedMass.NonlinearRelativeRemainderLimit

/-! Selection prices for physical readings ending at the j-th earlier
mesh point. The index may be fixed after the exponential rate has
been chosen. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Scan
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000


variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {T f z₁ c M : ℝ}

theorem grain_before (u : ∀ n, (v n).Retained) (hl : Tendsto (length v) atTop atTop)
    (t : Timing v) (j : ℕ) :
    ∀ᶠ n in atTop, (Base.grain (u n)).p ≤ (v n).j-j := by
  have hh := (tendsto_rpow_neg_atTop (show (0:ℝ) < 20 by norm_num)).comp hl
  have hr := (t.converge j).sqrt
  filter_upwards [hh.eventually_lt hr (Real.sqrt_pos.mpr (t.τ_pos j))] with n hn
  have hv : 0 < (v n).time := (v n).p.r.pos _
  have hs := (v n).stamp_pos j
  have hu : (v n).cut < (v n).stamp j := by
    rw [Real.sqrt_div hs.le] at hn
    have h := (lt_div_iff₀ (Real.sqrt_pos.mpr hv)).mp hn
    exact (pow_lt_pow_left₀ h (mul_nonneg (Real.rpow_pos_of_pos
      (v n).p.i.length_pos _).le (Real.sqrt_nonneg _)) (by decide : (2:ℕ) ≠ 0)).trans_eq
      (Real.sq_sqrt hs.le)
  by_contra h
  have he : (v n).j-j+1 ≤ (u n).k := Nat.lt_of_not_ge h
  exact not_lt_of_ge (((v n).p.r.increasing he ((u n).prior.trans (v n).inside.le)).trans
    (u n).start) hu

def gain {b : Visit (law P : Measure (Space Ω)) scope}
    (a : Base b) (j : ℕ) (d : Probe b.radius T) (z : Space Ω) :=
  centeredKernelStatistic (supply P) (fun u => d.eval (b.effAt j u)) z -
    reading (full b) d a.p a.a z

def error (D L : ℝ) := D*((1+Real.log L)^13/Real.sqrt L)

theorem error_limit (D : ℝ) : Tendsto (error D) atTop (𝓝 0) := by
  have hh := (tendsto_coarse_logPower_mul_rpow 13
    (show (1:ℝ)/4 ≤ 1/2 by norm_num)).const_mul D
  rw [mul_zero] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  rw [Real.rpow_neg hx,error,Real.sqrt_eq_rpow]
  ring

theorem paid (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup)
    (h : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B) (hz₁ : 0 < z₁) (hu : z₁ ≤ 1)
    (ha : 0 < c) (hf : 0 < f) (htest : 0 ≤ T) (M : ℝ) :
    ∃ K D : ℝ, 0 < K ∧ 0 < D ∧ ∀ {s : Course (Space Ω) m → Prop}
      {v : ℕ → Visit (law P : Measure (Space Ω)) s}, (∀ n, (v n).p.Origin W φ L B) →
      Tendsto (length v) atTop atTop → ∀ (a : ∀ n, Base (v n)) (j : ℕ) (Y : ℕ → Space Ω → ℝ),
      (∀ᶠ n in atTop, (a n).p ≤ (v n).j-j ∧
        SmallSegment (full (v n)) (a n).p ((v n).j-j) (a n).a (top (v n) j) f z₁ c K ∧
        ∃ d : Probe (v n).radius T, top (v n) j ≤ d.stop ∧
          ∀ t : ℝ, (supply P).real {z | t < |Y n z|} =
            (supply P).real {z | t < |gain (a n) j d z|}) →
      Paid v M Y (fun n => D*(v n).relative j ^ 2*(1+|Real.log ((v n).relative j)|)^4) := by
  let J := |rate M| + 1
  obtain ⟨K,D,N₀,hK,hD,hp⟩ := tested_path W φ m h hl hb hz₁ hu ha hf htest
    (show (1:ℝ) ≤ 20 by norm_num) (show 0 ≤ J by unfold J; positivity)
  refine ⟨K,D,hK,hD,?_⟩
  intro s v ho hlen a j Y hy
  refine ⟨fun n => error D (length v n),(error_limit D).comp hlen,J,
    by unfold J; linarith only [le_abs_self (rate M)],?_⟩
  filter_upwards [hy,hlen.eventually (eventually_ge_atTop N₀)] with n hn hN
  obtain ⟨hstart,hsmall,d,hstop,he⟩ := hn
  have hr : (v n).relative j ≤ 1 := by
    rw [← top_scale]
    exact (div_le_one (v n).radius_pos).mpr (top_le _)
  have hc := hp (ho n) hN (full (v n)) d ((a n).segment j hstart) hstop hsmall (top_scale j).le hr
  have heq : reading (full (v n)) d ((v n).j-j) (top (v n) j) =
      centeredKernelStatistic (supply P) (fun u => d.eval ((v n).effAt j u)) := by
    rw [reading,top_field (ho n).regular]
  rw [heq] at hc
  have ha := (he (D*envelope (length v n) ((v n).relative j) 8)).le.trans hc
  rw [← ofReal_measureReal (μ := (law P : Measure (Space Ω))) (measure_ne_top _ _)]
  apply ENNReal.ofReal_le_ofReal
  rw [neg_mul]
  have hid (s r : ℝ) : D*envelope s r 8 = D*r^2*(1+|Real.log r|)^4+error D s := by
    unfold envelope error
    ring
  rw [hid] at ha
  simp only [Real.norm_eq_abs]
  exact ha

end Critical.Shield.Alarm.OffBall.Source.Scan
