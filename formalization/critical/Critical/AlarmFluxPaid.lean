import Critical.AlarmFluxSuffix
import Critical.JointScanSeries

/-! Charges at the two possible base radii are added only once.
All screening changes are strictly before the visited decision. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) {q : Seed.Plan β} (m : Method q.setup) {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}

  {T C f z₁ c : ℝ}

section
variable {m}

def Entry (a : Scan.Base v) (T C : ℝ) : Prop :=
  ∀ d : Scan.Probe v.radius T, a.a ≤ d.stop →
    Nonempty (Increment.Marked (supply P) (reading (full v) d a.p a.a)
      v.p.i.length (Real.exp a.a/v.radius) C 8)

theorem base_price (P : ProbabilityMeasure Ω) (hC : 1 ≤ C) {J : ℝ} (hj : 0 ≤ J) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℝ in atTop, ∀ {R a r η : ℝ}, r ≤ a → Real.exp a ≤ R →
      1+|Real.log (Real.exp r/R)| ≤ 20*(1+Real.log N) → Real.exp a/R ≤ η → η ≤ 1 →
      ∀ {Y : Space Ω → ℝ}, Increment.Marked (supply P) Y N (Real.exp a/R) C 8 →
      (supply P).real {z | D*envelope N η 8 < |Y z|} ≤ Real.exp (-(J*N)) := by
  let A := max C 20
  have hc := zero_lt_one.trans_le hC
  have ha : 0 < A := hc.trans_le (le_max_left _ _)
  have hj' : 0 < J+1 := by positivity
  obtain ⟨D,hD,ht⟩ := Suffix.total (μ := supply P) (marked_pos ha hj')
    (le_trans hC (le_max_left _ _)) zero_lt_one J
  refine ⟨D,hD,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),ht,charge (μ := supply P) ha hj'] with N hn hb hq
  intro R a r η hr hR hlog he hu Y hY
  have hp := (Real.exp_pos _).trans_le hR
  have hL := Real.log_nonneg hn
  have h : Suffix.Layout (fun _ => r) 0 R 1 a N A :=
    ⟨hlog.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)),
      by intro i hi; omega,hr,hR,zero_lt_one,hn,hC.trans (le_max_left _ _)⟩
  have hh := hq (by positivity) (h.logs hr le_rfl)
    (inflate hY hc.le (le_max_left C 20) hn (by positivity))
  have hs : (supply P).real {z | price (Increment.marked A (J+1)) N (Real.exp a/R) < |Y z|}
      ≤ 5*Real.exp (-((J+1)*N)) := hh.trans (by gcongr; norm_num)
  simpa only [sub_zero] using hb h (fun _ _ => 0) Y he hu (by intro i hi; omega)
    (by simpa only [sub_zero] using hs)

end

theorem paid (h : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B) (hz₁ : 0 < z₁) (hu : z₁ ≤ 1)
    (ha : 0 < c) (hf : 0 < f) (htest : 0 ≤ T) (hC : 1 ≤ C) (M : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {s : Course (Space Ω) m → Prop}
      {v : ℕ → Visit (law P : Measure (Space Ω)) s}, (∀ n, (v n).p.Origin W φ L B) →
      Tendsto (length v) atTop atTop → PointEstimates v f z₁ c → ∀ (a : ∀ n, Scan.Base (v n))
      (j : ℕ) (Y : ℕ → Space Ω → ℝ),
      (∀ᶠ n in atTop, (a n).p ≤ (v n).j-j ∧ Entry (a n) T C ∧
        ∃ d : Scan.Probe (v n).radius T, Scan.top (v n) j ≤ d.stop ∧
          ∀ t : ℝ, (supply P).real {z | t < |Y n z|} =
            (supply P).real {z | t < |reading (full (v n)) d ((v n).j-j) (Scan.top (v n) j) z|}) →
      Paid v M Y (fun n => D*(v n).relative j ^ 2*(1+|Real.log ((v n).relative j)|)^4) := by
  let J := |Alarm.rate M|+1
  have hJ : 0 < J := by unfold J; positivity
  obtain ⟨K,U,N₀,hK,hU,hp⟩ := Mark.tested_path W φ m h hl hb hz₁ hu ha hf htest
    (show (1:ℝ) ≤ 20 by norm_num) (show 0 ≤ J+1 by positivity)
  obtain ⟨V,hV,hbase⟩ := base_price P hC (show 0 ≤ J+1 by positivity)
  let D := U+V
  refine ⟨D,add_pos hU hV,?_⟩
  intro s v ho hlen he a j Y hy
  refine ⟨fun n => Scan.error D (length v n),(Scan.error_limit D).comp hlen,J,
    by unfold J; linarith only [le_abs_self (Alarm.rate M)],?_⟩
  filter_upwards [hy,hlen.eventually (eventually_ge_atTop N₀),hlen.eventually hbase,
    hlen.eventually (eventually_ge_atTop (1:ℝ)),point_segments he a j hK] with n hn hN hh h₁ hs
  obtain ⟨hstart,he₀,d,hstop,heq⟩ := hn
  have hr : (v n).relative j ≤ 1 := by
    rw [← top_scale]
    exact (div_le_one (v n).radius_pos).mpr (top_le _)
  let u := (a n).segment j hstart
  have hc := hp (ho n) hN (full (v n)) d u hstop hs (top_scale j).le hr
  have hx := hh (a n).inside.1 ((Real.exp_le_exp.mpr u.ordered).trans u.radius) (a n).depth
    ((div_le_div_of_nonneg_right (Real.exp_le_exp.mpr u.ordered) (v n).radius_pos.le).trans (top_scale j).le)
    hr (Classical.choice (he₀ d (u.ordered.trans hstop)))
  have hz := (measureReal_union_le _ _).trans (add_le_add hc hx)
  have hsum : (supply P).real {z | D*envelope (length v n) ((v n).relative j) 8 < |Y n z|} ≤
      Real.exp (-(J*length v n)) := by
    rw [heq]
    refine (measureReal_mono ?_).trans (hz.trans ?_)
    · intro z ht
      by_contra ht'
      obtain ⟨h₁,h₂⟩ := not_or.mp (show ¬ (_ ∨ _) from ht')
      simp only [Set.mem_setOf_eq] at h₁ h₂ ht
      rw [show D = U+V from rfl,add_mul] at ht
      apply not_lt_of_ge _ ht
      refine le_trans ?_ (add_le_add (le_of_not_gt h₁) (le_of_not_gt h₂))
      exact (le_of_eq (congrArg abs (sub_add_cancel _ _).symm)).trans (abs_add_le _ _)
    · rw [← two_mul,show -(J*length v n) = length v n + -((J+1)*length v n) by ring,Real.exp_add]
      exact mul_le_mul_of_nonneg_right ((by linarith : 2 ≤ length v n + 1).trans
        (Real.add_one_le_exp _)) (Real.exp_nonneg _)
  rw [← ofReal_measureReal (μ := (law P : Measure (Space Ω))) (measure_ne_top _ _)]
  apply ENNReal.ofReal_le_ofReal
  rw [neg_mul]
  have hid (s r : ℝ) : D*envelope s r 8 = D*r^2*(1+|Real.log r|)^4+Scan.error D s := by
    unfold envelope Scan.error
    ring
  rw [hid] at hsum
  simpa only [Real.norm_eq_abs] using hsum

end Critical.Shield.Alarm.OffBall.Source.Mark

