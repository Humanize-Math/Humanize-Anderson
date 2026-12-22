import Critical.MeterTruncation

/-! Any second representation on the same small displacements has the
same signed reading up to the two truncation errors. -/

noncomputable section
namespace Critical.Tangent.Truncation
open Filter MeasureTheory Set Topology
set_option maxHeartbeats 260000
variable {E Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {x : E} {T M b δ : ℝ} {S : Set Ω}
    {d : Ω → ℝ} {f : E × ℝ → Ω → ℝ}



theorem Regular.near (h : Regular μ f x S d M b) (ht : 0 < T) (he : 0 < δ)
    (hc : b*T ≤ δ) (hm : M/T ≤ δ) :
    ∀ᶠ u in 𝓝 x, ∀ {g : E × ℝ → Ω → ℝ} {S' : Set Ω} {d' : Ω → ℝ} {M' b' : ℝ},
      Regular μ g u S' d' M' b' → b'*T ≤ δ → M'/T ≤ δ →
      (∀ᶠ p in offsets u, f p = g p) →
      |(∫ z in S', d' z ∂μ) - (∫ z in S, d z ∂μ)| ≤ 6*δ := by
  have hh : Tendsto (fun u : E => (u,(0:ℝ))) (𝓝 x) (𝓝 (x,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [hh.eventually (eventually_eventually_nhds.mpr
    (eventually_nhdsWithin_iff.mp (h.compare ht he)))] with u hu
  intro g S' d' M' b' h' hc' hm' hs
  have h₀ : ∀ᶠ p in offsets u,
      |average μ f T p - (∫ z in S, d z ∂μ)| ≤ b*T+δ+M/T :=
    eventually_nhdsWithin_iff.mpr hu
  let v (n : ℕ) := (u,1/((n:ℝ)+1))
  have hv : Tendsto v atTop (offsets u) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.prodMk_nhds tendsto_one_div_add_atTop_nhds_zero_nat,
      .of_forall fun n => (by change 1/((n:ℝ)+1) ≠ 0; positivity)⟩
  obtain ⟨n,hf,hg,heq⟩ := (hv.eventually (h₀.and ((h'.compare ht he).and hs))).exists
  have hh' : average μ f T (v n) = average μ g T (v n) := by
    unfold average
    rw [heq]
  rw [← hh',abs_sub_comm] at hg
  exact (abs_sub_le _ (average μ f T (v n)) _).trans
    ((add_le_add hg hf).trans (by linarith only [hc,hm,hc',hm']))

variable {A Y N c : ℝ}

def Measured (μ : Measure Ω) (f : E × ℝ → Ω → ℝ) (x : E) (A Y v : ℝ) : Prop :=
  ∃ (S : Set Ω) (d : Ω → ℝ), Regular μ f x S d (Real.exp (Y*A)) (Real.exp (-(Y+2)*A)) ∧
    v = ∫ z in S, d z ∂μ

theorem Measured.near {v : ℝ} (h : Measured μ f x A Y v)
    (hy : 0 ≤ Y) (ha : 2*Y ≤ A) :
    ∀ᶠ u in 𝓝 x, ∀ {g : E × ℝ → Ω → ℝ} {B v' : ℝ},
      Measured μ g u B Y v' → A ≤ B → B ≤ A+1 →
      (∀ᶠ p in offsets u, f p = g p) → |v'-v| ≤ 6*Real.exp (-A/2) := by
  obtain ⟨S,d,h,rfl⟩ := h
  let T := Real.exp ((Y+1)*A)
  have hc (B : ℝ) (hb : A ≤ B) :
      Real.exp (-(Y+2)*B)*T ≤ Real.exp (-A/2) := by
    unfold T
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [ha,hy,hb,mul_le_mul_of_nonneg_left hb hy]
  have hm (B : ℝ) (hb : B ≤ A+1) : Real.exp (Y*B)/T ≤ Real.exp (-A/2) := by
    unfold T
    rw [← Real.exp_sub,Real.exp_le_exp]
    linarith only [ha,mul_le_mul_of_nonneg_left hb hy]
  filter_upwards [h.near (Real.exp_pos _) (Real.exp_pos _) (hc A le_rfl)
    (hm A (by linarith))] with u hu
  intro g B v' hv hl hr he
  obtain ⟨S',d',h',rfl⟩ := hv
  exact hu h' (hc B hl) (hm B hr) he

end Critical.Tangent.Truncation
