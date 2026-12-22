import Critical.AnnulusFreeBalanceForm

noncomputable section
namespace Critical.Tangent.FreeSum.Response
open MeasureTheory Metric FixedMass PAM4D
open scoped ENNReal FixedMass Classical
local instance whirlGradientSensorInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance whirlGradientSensorVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 780000

variable {E Ω α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n L : ℕ} [NeZero n] [Fintype α]
    {r : Regions UnitTorus μ} {x : UnitTorus} {N θ C R g d₀ ℓ K : ℝ}
    {a : α → Cell n} {b : Response μ n E} {Z : Cell n → Ω → ℝ}
    {d : b.Ready r x N θ C R g a Z} {hm : 4*L ≤ n}
local notation "Q" => allowance N θ
local notation "W" => C*Real.log N/n
local notation "S" => UnitTorus × UnitTorus
local notation "σ" => (volume : Measure UnitTorus)
local notation "π₀" => Measure.prod (σ) (σ)
local notation "U" => patch (1/(n:ℝ)) ℓ 0
local notation "λ₀" => Measure.real (π₀) (U)



open Cylindrical.Channel

variable {l : ℕ} {H : Set Ω} {J : Response μ n (Directions l)}
local notation "index" => (Subtype.val : aperture n (W) → Cell n)

structure JointForms (r : Regions UnitTorus μ) (x : UnitTorus)
    (w : ℝ) (Y : S → Cell n → Ω → ((Directions l) →L[ℝ] ℝ)) : Prop where
  measured : ∀ i, StronglyMeasurable (fun p : (S) × Ω => Y p.1 i p.2)
  near : ∀ (a : aperture n w) i, StronglyMeasurable[(inferInstance : MeasurableSpace (S)).prod
    (r.completed.info (closedBall (tile x i) w))] (fun p : (S) × Ω => Y p.1 (i+a.val) p.2)

variable {Y : S → Cell n → Ω → ((Directions l) →L[ℝ] ℝ)} {X : Cell n → Ω → ((Directions l) →L[ℝ] ℝ)}
  {F : S → Cell n → Ω → ((Directions l) →L[ℝ] ℝ)}


variable {w : ℝ} {a₁ : ℝ} {U₁ : Cell n → Ω → ((Directions l) →L[ℝ] ℝ)}

omit [IsProbabilityMeasure μ] [NeZero n] in
theorem JointForms.integrable (h : JointForms r x w Y) (hy : ∀ t i z, ‖Y t i z‖ ≤ a₁)
    (i : Cell n) (z : Ω) : IntegrableOn (fun t => Y t i z) (U) (π₀) := by
  refine (integrable_const a₁).mono' ?_ (Filter.Eventually.of_forall fun t => hy t i z)
  have he : StronglyMeasurable (fun t => Y t i z) :=
    (h.measured i).comp_measurable (measurable_id.prodMk measurable_const)
  exact he.aestronglyMeasurable

omit [IsProbabilityMeasure μ] in
theorem JointForms.sensitive (h : JointForms r x (W) Y)
    (hs : J.Screened r H x (W))
    (d₁ : J.Base r.completed x N θ C g K index) (hp : 0 < (λ₀))
    (h0 : ∀ z i j, j-i ∉ Set.range index → ∀ u : Directions l,
      u = J.basis i ∨ u = J.primitive i z → U₁ j z u = 0 ∧ ∀ t, Y t j z u = 0)
    (ha : ∀ i, StronglyMeasurable (U₁ i))
    (hl : ∀ a : aperture n (W), ∀ i, StronglyMeasurable[r.completed.info
      (closedBall (tile x i) (W))] (U₁ (i+a.val)))
    (hy : ∀ t i z, ‖Y t i z‖ ≤ K*g/8)
    (hx : ∀ i z, ‖U₁ i z‖ ≤ K*g/8)
    (t : S) : Sensing d₁ (balanceForm ℓ Y U₁ t) := by
  have hci := h.integrable (ℓ:=ℓ) hy
  have ha' (i : Cell n) : StronglyMeasurable (balanceForm ℓ Y U₁ t i) :=
    balanceForm_strong (Y:=Y) (D:=U₁) (h.measured i) (ha i) t
  have hl' (a : aperture n (W)) (i : Cell n) :
      StronglyMeasurable[r.completed.info (closedBall (tile x i) (W))]
        (balanceForm ℓ Y U₁ t (i+a.val)) := by
    exact balanceForm_strong (m₀:=r.completed.info (closedBall (tile x i) (W))) (Y:=Y)
      (D:=U₁) (h.near a i) (hl a i) t
  refine ⟨?_,fun i => Filter.Eventually.of_forall fun z => balanceForm_estimate hp hy hx t i z,
    fun _ _ => beam_link (ha' _) stronglyMeasurable_const,
    fun _ i => beam_link (ha' _) (hs.strong i),
    fun a i => beam_link (m:=r.completed.info (closedBall (tile x i) (W))) (hl' a i)
      stronglyMeasurable_const,
    fun a i => beam_link (m:=r.completed.info (closedBall (tile x i) (W))) (hl' a i)
      (hs.localValue i)⟩
  intro z i j hnot
  have he (u : Directions l) (hu : u = J.basis i ∨ u = J.primitive i z) :
      balanceForm ℓ Y U₁ t j z u = 0 := by
    obtain ⟨hd,hv⟩ := h0 z i j hnot u hu
    rw [balanceForm, ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.sub_apply, meanForm_apply hci]
    simp only [meanPatch,hv,hd,integral_zero,mul_zero,sub_zero,add_zero,smul_zero]
  exact ⟨he _ (Or.inl rfl),he _ (Or.inr rfl)⟩

omit [IsProbabilityMeasure μ] [NeZero n] in
theorem focused_small (hk : 0 ≤ K) (hg : 0 < g) (i : Cell n) (z : Ω) :
    ‖focused μ r H x w (K/8*g) X i z‖ ≤ K*g/8 :=
  by
    refine le_trans (aperture_bound (F:=X i) (x:=tile x i) (H:=H) (μ:=μ) (r:=r)
      (R:=w/4) (show 0 ≤ K/8*g by positivity) z) ?_
    exact le_of_eq (by ring)

omit [IsProbabilityMeasure μ] in
theorem Screened.balanced (hs : J.Screened r H x (W))
    (d₁ : J.Base r.completed x N θ C g K index) (hk : 0 ≤ K)
    (hx : J.D = focused μ r H x (C*Real.log N/n) (K/8*g) X) (hp : 0 < (λ₀)) (h : JointForms r x (W) (fun v => focused μ r H x (C*Real.log N/n) (K/8*g) (F v))) (t : S) :
    Sensing d₁ (balanceForm ℓ (fun v => focused μ r H x (C*Real.log N/n) (K/8*g) (F v)) J.D t) := by
  have ha (i : Cell n) : StronglyMeasurable (J.D i) := by
    rw [hx]
    exact hs.ambient _
  have hn (a : aperture n (W)) (i : Cell n) :
      StronglyMeasurable[r.completed.info (closedBall (tile x i) (W))] (J.D (i+a.val)) := by
    rw [hx]
    exact hs.near _ _
  have hb (i : Cell n) (z : Ω) : ‖J.D i z‖ ≤ K*g/8 := by
    rw [hx]
    exact focused_small hk d₁.positive i z
  refine h.sensitive hs d₁ hp ?_ ha hn (fun _ => focused_small hk d₁.positive) hb t
  intro z i j hnot u hu
  have hz (e : Cell n → Ω → ((Directions l) →L[ℝ] ℝ)) := hs.off (F:=e) (c:=K/8*g) z i j hnot
  rw [hx]
  rcases hu with rfl | rfl
  · exact ⟨(hz X).1,fun v => (hz (F v)).1⟩
  · exact ⟨(hz X).2,fun v => (hz (F v)).2⟩

end Critical.Tangent.FreeSum.Response
