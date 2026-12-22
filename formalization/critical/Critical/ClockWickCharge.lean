import Critical.ClockWickPrefix

/-! Quantitative projection bound for the measured kinetic derivative. -/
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

open TwoLoop.Physical.Character
variable {b : Visit (law P : Measure (Space Ω)) scope}

variable {r : b.Retained} {j : ℕ} {t : ℝ}


open TwoLoop.Physical TwoLoop.Quadrature TwoLoop.Return.Difference

variable {N δ : ℝ}




namespace WickPrefix
open MeanPath


theorem radius (hβ : 0 < β) :
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      b.p.i.length = N → b.p.Origin W φ L B →
      ∀ r : b.Retained, ∀ j ≤ r.k, ∀ t ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
        t < 0 ∧ 2*Real.pi*Real.exp t ≤ 1 ∧ Real.exp t^2 ≤ N⁻¹ := by
  have he := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1:ℝ) β hβ
  filter_upwards [he.eventually (gt_mem_nhds zero_lt_one),
    eventually_ge_atTop ((2*Real.pi)^2),eventually_gt_atTop (1:ℝ)] with N h h₁ hn
  intro b ha ho r j hj t ht
  change N^(1:ℝ)*Real.exp (-β*N) < 1 at h
  have hp := zero_lt_one.trans hn
  rw [Real.rpow_one,mul_comm,← lt_div_iff₀ hp,one_div] at h
  subst N
  have ht' : Real.exp t^2 ≤ b.p.i.length⁻¹ := by
    refine (r.smooth_times hj ht).2.trans
      ((b.p.r.last (j+1) ((hj.trans r.prior).trans_lt b.inside)).trans
        ((Real.exp_le_exp.mpr ?_).trans h.le))
    linarith only [mul_le_mul_of_nonneg_left ho.high hβ.le]
  refine ⟨?_,?_,ht'⟩
  · have hh := ht'.trans_lt (inv_lt_one_of_one_lt₀ hn)
    exact Real.exp_lt_one_iff.mp (lt_of_not_ge fun h' => not_le.mpr hh (one_le_pow₀ h'))
  · apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow,one_pow]
    exact (mul_le_mul h₁ ht' (sq_nonneg _) hp.le).trans_eq (mul_inv_cancel₀ hp.ne')

theorem charge {u C D b f w a : ℝ} (hn : 1 ≤ N)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hu : 0 ≤ u)
    (hb : 0 ≤ b ∧ b ≤ C/N) (hf : 0 ≤ f ∧ f ≤ tiny N^249)
    (hw : w ≤ D/N*u + D*tiny N^1017 + D/N*tiny N^249)
    (ha : a^2 ≤ N⁻¹) :
    w + (b^2+b*f+a^2*f^2) ≤ (3*D+C^2+C+1)*(N⁻¹*u+tiny N^761) := by
  have hz := zero_lt_one.trans_le hn
  have ht := tiny_pos hz
  have hs (i : ℕ) (hi : 761 ≤ i) := pow_le_pow_of_le_one ht.le (tiny_small hn) hi
  have h₁ : b^2 ≤ C^2*tiny N^761 := by
    refine (pow_le_pow_left₀ hb.1 hb.2 2).trans ?_
    rw [div_eq_mul_inv,mul_pow,← tiny_512 hz,← pow_mul]
    exact mul_le_mul_of_nonneg_left (hs _ (by decide)) (sq_nonneg _)
  have he (A : ℝ) : A/N*tiny N^249 = A*tiny N^761 := by
    rw [div_eq_mul_inv,mul_assoc,← tiny_512 hz,← pow_add]
  have h₂ : b*f ≤ C*tiny N^761 :=
    (mul_le_mul hb.2 hf.2 hf.1 (by positivity)).trans_eq (he C)
  have h₃ : a^2*f^2 ≤ tiny N^761 := by
    refine (mul_le_mul ha (pow_le_pow_left₀ hf.1 hf.2 2) (sq_nonneg _) (by positivity)).trans ?_
    rw [← tiny_512 hz,← pow_mul,← pow_add]
    exact hs _ (by decide)
  rw [he D,div_eq_mul_inv] at hw
  linarith only [hw,h₁,h₂,h₃,mul_le_mul_of_nonneg_left (hs 1017 (by decide)) hD,
    show 0 ≤ (2*D+C^2+C+1)*(N⁻¹*u) by positivity,
    show 0 ≤ D*tiny N^761 by positivity]

end WickPrefix

theorem PeelControl.kinetic_speed (h : PeelControl W φ q m L B J rates e)
    (hb : 0 < B) (d : Family m) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      N ≤ b.p.i.length → ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ r : b.Retained, ∀ j ≤ r.k, ∀ t ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
        radiusTime t ≤ 1 ∧ ∀ i l, |kineticSpeed r j t i l| ≤
          C*(N⁻¹*Real.exp (-(t-r.logRadius 0))+tiny N^761) := by
  obtain ⟨C,D,hC,hD,hp⟩ := WickPrefix.cumulants (scope:=scope) h hb d
  obtain ⟨A,hA,ha⟩ := kinetic_due (scope:=scope) (W:=W) (φ:=φ) (L:=L+1) (B:=B)
  obtain ⟨X,hX⟩ := eventually_atTop.mp (hp.and (WickPrefix.radius (scope:=scope)
    (W:=W) (φ:=φ) (L:=L+1) (B:=B) q.setup.beta))
  refine ⟨A*(3*D+C^2+C+1),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop X,eventually_ge_atTop (1:ℝ)] with N hX' hN
  intro b hl hv r j hj t ht
  obtain ⟨hp,hr⟩ := hX _ (hX'.trans hl)
  obtain ⟨h₀,hπ,hr⟩ := hr b rfl hv.1.origin r _ hj t ht
  obtain ⟨hc,hf,hw⟩ := hp b rfl hv _ (hj.trans r.prior)
    t (scan_arc (hj.trans r.prior) (retained_arc r hj ht))
  refine ⟨pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr h₀.le),?_⟩
  have he : b.p.r.logPoint 0 = r.logRadius 0 := by
    rw [Mesh.logPoint,min_eq_left (Nat.zero_le _),Visit.Retained.logRadius,if_pos (Nat.zero_le _)]
  rw [he] at hw
  have hq := WickPrefix.charge (hN.trans hl) hC hD (Real.exp_pos _).le hc hf hw hr
  simp only [MeanPath.level,MeanPath.value,MeanPath.weight,retained_field hv.1.origin r hj ht] at hq
  have hz := zero_lt_one.trans_le hN
  intro i l
  refine (ha hv.1.origin d.moving hj ht h₀ hπ i l).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hA
  unfold Force.Mean.due
  simp only [Real.exp_zero,div_one]
  refine hq.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity))
  · exact mul_le_mul_of_nonneg_right (by simpa only [one_div] using one_div_le_one_div_of_le hz hl) (Real.exp_pos _).le
  · exact pow_le_pow_left₀ (tiny_pos b.p.i.length_pos).le
      (Real.rpow_le_rpow_of_nonpos hz hl (by norm_num)) _

end Critical.Shield.Method
