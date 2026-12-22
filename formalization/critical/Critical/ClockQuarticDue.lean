import Critical.ClockQuarticJump

/-! Upgrade the first slot to the power required for the fourth-order remainder. -/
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


theorem projected_first (h : PeelControl W φ q m L B J rates e) (hb : 0 < B) (d : Family m) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      b.p.i.length = N → ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ r : b.Retained, ∀ j ≤ r.k, ∀ t ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
        Mean.price μ₀ (r.field j t) t ≤ C*tiny N^505 := by
  let A := rates.height φ β J
  let M := capConstant A
  have hM : 0 ≤ M := (cap_pos A).le
  have he : (truncated e).z ≤ 1 := min_le_right _ _
  obtain ⟨K,D,hK,hD,hp⟩ := MeanPath.covariance W φ m L J A
    d.profiles d.moving hb he
  obtain ⟨U,C,hU,hC,hu⟩ := MeanPath.smooth W φ m L B J d.profiles d.moving he
  let H := MeanPath.factor C D M q.setup.loss.K
  have hH : 0 ≤ H := (MeanPath.factor_pos hC hD hM q.setup.loss.pos.le).le
  refine ⟨H,hH,?_⟩
  unfold During at hp
  filter_upwards [hp,hu,upto (scope:=scope) h hK,upto (scope:=scope) h hU,
    eventually_ge_atTop (1:ℝ),tiny_margins (2*C)] with N hp hu h₁ h₂ hN hm
  intro b ha hv r j hj t ht
  subst N
  have hs {i} (hi : i ≤ b.j) : priorSafe b.p P i := fun l hl => hv.2.1 l (hl.trans_le hi)
  have hc (i) (hi : i ≤ b.j) (y) (hy : y ∈ b.p.r.arc i) :
      value b.p P i y ≤ H*tiny b.p.i.length^505 := by
    have hk := hi.trans_lt b.inside
    have hh : MeanPath.Bounds b.p P i y C D M := by
      constructor
      · intro l s h
        have h₀ := h.1.trans hi
        exact hu b.p rfl hv.1 l (h₀.trans_lt b.inside) s h.2.1 (hs h₀)
          (h₂ b rfl hv l h₀ s h.2.1)
      · intro l s h
        have h₀ := h.1.trans hi
        have ha := facts hv.1 d.moving (h₀.trans_lt b.inside) (hs h₀) h.2.1
        exact ⟨(abs_nonneg _).trans ha.1.ge,cap_bound hv.1 d.moving
          (h₀.trans_lt b.inside) (hs h₀) h.2.1 (near hv h₀ h.2.1)⟩
      · intro l s h
        have h₀ := h.1.trans hi
        exact hp b.p rfl hv.1 l (h₀.trans_lt b.inside) s h.2.1 (near hv h₀ h.2.1)
          (hs h₀) (h₁ b rfl hv l h₀ s h.2.1)
    exact gronwall hh hy hN hC hD hM q.setup.loss.pos.le (lifespan hv.1 hk (hs hi) hy) hm
  have hk := hj.trans r.prior
  have hy := scan_arc hk (retained_arc r hj ht)
  have hh := hc j hk t hy
  rw [MeanPath.value,retained_field hv.1.origin r hj ht] at hh
  exact hh

theorem sharp_due {u C D b f w a : ℝ} (hn : 1 ≤ N)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hu : 0 ≤ u)
    (hb : 0 ≤ b ∧ b ≤ C/N) (hf : 0 ≤ f ∧ f ≤ tiny N^504)
    (hw : w ≤ D/N*u + D*tiny N^1017 + D/N*tiny N^249)
    (ha : a^2 ≤ 1) :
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
    (mul_le_mul hb.2 (hf.2.trans (pow_le_pow_of_le_one ht.le (tiny_small hn)
      (by decide : 249 ≤ 504))) hf.1 (by positivity)).trans_eq (he C)
  have h₃ : a^2*f^2 ≤ tiny N^761 := by
    refine (mul_le_of_le_one_left (sq_nonneg _) ha).trans ((pow_le_pow_left₀ hf.1 hf.2 2).trans ?_)
    rw [← pow_mul]
    exact hs _ (by decide)
  rw [he D,div_eq_mul_inv] at hw
  linarith only [hw,h₁,h₂,h₃,mul_le_mul_of_nonneg_left (hs 1017 (by decide)) hD,
    show 0 ≤ (2*D+C^2+C+1)*(N⁻¹*u) by positivity,
    show 0 ≤ D*tiny N^761 by positivity]

theorem quartic_due (h : PeelControl W φ q m L B J rates e) (hb : 0 < B) (d : Family m)
    {A : ℝ} (hA : 0 ≤ A) :
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      b.p.i.length = N → ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ r : b.Retained, ∀ j ≤ r.k, ∀ t ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
        A * Mean.price μ₀ (r.field j t) t ≤ 1/2000000000000 ∧
        ∀ y : ℝ, t < y → A*Mean.due μ₀ (r.field j t) t y ≤ threshold N (r.logRadius 0) t := by
  obtain ⟨C,D,hC,hD,hp⟩ := cumulants (scope:=scope) h hb d
  obtain ⟨F,hF,hf⟩ := projected_first (scope:=scope) h hb d
  have hpos : 0 ≤ A*(3*D+C^2+C+1) := by positivity
  filter_upwards [hp,hf,eventually_ge_atTop (1:ℝ),tiny_margins F,tiny_margins (2000000000000*A),
    threshold_eventually hpos] with N hp hf hn h₁ h₂ h₃
  intro b hl hv r j hj t ht
  subst N
  have hN := b.p.i.length_pos
  have hz := tiny_pos hN
  have hu := hf b rfl hv r j hj t ht
  have hu' : Mean.price μ₀ (r.field j t) t ≤ tiny b.p.i.length^504 := by
    linarith only [hu,mul_le_mul_of_nonneg_right h₁ (pow_nonneg hz.le 504),pow_nonneg hz.le 504]
  constructor
  · have hs := hu'.trans (pow_le_pow_of_le_one hz.le (tiny_small hn) (by decide : 1 ≤ 504))
    rw [pow_one] at hs
    linarith only [h₂,mul_le_mul_of_nonneg_left hs hA]
  intro y hy
  have hk := hj.trans r.prior
  obtain ⟨hm,_,hw⟩ := hp b rfl hv j hk t (scan_arc hk (retained_arc r hj ht))
  have he : b.p.r.logPoint 0 = r.logRadius 0 := by
    rw [Mesh.logPoint,min_eq_left (Nat.zero_le _),Visit.Retained.logRadius,if_pos (Nat.zero_le _)]
  rw [MeanPath.weight,retained_field hv.1.origin r hj ht,he] at hw
  rw [MeanPath.level,retained_field hv.1.origin r hj ht] at hm
  have ha : (Real.exp t/Real.exp y)^2 ≤ 1 :=
    pow_le_one₀ (by positivity) ((div_le_one (by positivity)).mpr (Real.exp_le_exp.mpr hy.le))
  have hq := sharp_due hn hC hD (Real.exp_pos _).le hm ⟨Mean.price_nonneg _ _ _,hu'⟩ hw ha
  have hd := (h₃ (r.logRadius 0) t).1
  rw [mul_assoc] at hd
  exact (mul_le_mul_of_nonneg_left hq hA).trans hd

end WickPrefix
end Critical.Shield.Method
