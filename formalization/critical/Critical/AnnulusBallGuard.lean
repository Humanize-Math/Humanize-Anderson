import Critical.AnnulusBallArea

noncomputable section
namespace Critical.Tangent.Even
open MeasureTheory Set
set_option maxHeartbeats 200000

variable {α Z : Type} [MeasurableSpace α] [MeasurableSpace Z] {μ : Measure α}
    {S : Z → Set α} {F G : α → Z → ℝ} {D E : ℝ}

/-- The envelope has one null set for all spatial locations. Only its
restriction to the indicated spatial events is needed. -/
def Guard (μ : Measure α) (S : Z → Set α) (F : α → Z → ℝ) (D : ℝ) :=
  ∃ Y : α → Z → ℝ, Measurable (Function.uncurry Y) ∧ (∀ z x,0 ≤ Y z x) ∧
    (∀ z,∃ b : ℝ, ∀ x,Y z x ≤ b) ∧
    (∀ x, Bound μ 128 (fun z => Y z x) D) ∧
    ∀ᵐ z ∂μ, ∀ x, z ∈ S x → F z x ≤ Y z x

namespace Guard

theorem mono (h : Guard μ S F D) (he : D ≤ E) : Guard μ S F E := by
  obtain ⟨Y,hY,hy,hb,hc,hm⟩ := h
  exact ⟨Y,hY,hy,hb,fun x => (hc x).mono he,hm⟩

theorem add (h : Guard μ S F D) (e : Guard μ S G E) :
    Guard μ S (fun z x => F z x + G z x) (D+E) := by
  obtain ⟨Y,hY,hy,hb,hc,hm⟩ := h
  obtain ⟨T,hT,ht,hu,hv,ha⟩ := e
  refine ⟨fun z x => Y z x + T z x,hY.add hT,fun z x => add_nonneg (hy z x) (ht z x),?_,
    fun x => (hc x).add (hv x) (by decide),?_⟩
  · intro z
    obtain ⟨b,hb⟩ := hb z
    obtain ⟨u,hu⟩ := hu z
    exact ⟨b+u,fun x => add_le_add (hb x) (hu x)⟩
  filter_upwards [hm,ha] with z h₁ h₂
  exact fun x hx => add_le_add (h₁ x hx) (h₂ x hx)

theorem scale (h : Guard μ S F D) (he : 0 ≤ E) :
    Guard μ S (fun z x => E * F z x) (E*D) := by
  obtain ⟨Y,hY,hy,hb,hc,hm⟩ := h
  refine ⟨fun z x => E * Y z x,measurable_const.mul hY,
    fun z x => mul_nonneg he (hy z x),?_,?_,?_⟩
  · intro z
    obtain ⟨b,hb⟩ := hb z
    exact ⟨E*b,fun x => mul_le_mul_of_nonneg_left (hb x) he⟩
  · intro x
    have hh := (hc x).scale E
    rw [Real.norm_of_nonneg he] at hh
    exact hh
  exact hm.mono fun _ hz x hx => mul_le_mul_of_nonneg_left (hz x hx) he

theorem paid (hs : MeasurableSet {u : α × Z | u.1 ∈ S u.2}) (hf : Measurable (Function.uncurry F))
    (hn : ∀ z x,0 ≤ F z x) (hb : ∀ z,∃ b : ℝ, ∀ x,F z x ≤ b)
    (hc : ∀ x, Bound μ 128 ((S x).indicator (fun z => F z x)) D) :
    Guard μ S F D := by
  let Y z x := (S x).indicator (fun u => F u x) z
  refine ⟨Y,?_,fun _ x => indicator_nonneg (fun z _ => hn z x) _,?_,hc,?_⟩
  · have hh : Function.uncurry Y = {u : α × Z | u.1 ∈ S u.2}.indicator
        (Function.uncurry F) := by
      funext z
      by_cases hz : z.1 ∈ S z.2 <;> simp [Y,Function.uncurry,hz]
    exact hh.symm ▸ hf.indicator hs
  · intro z
    obtain ⟨b,hb⟩ := hb z
    refine ⟨b,fun x => ?_⟩
    by_cases hz : z ∈ S x
    · exact (indicator_of_mem hz _).trans_le (hb x)
    exact (indicator_of_not_mem hz _).trans_le ((hn z x).trans (hb x))
  exact .of_forall fun _ x hz => (indicator_of_mem hz (fun z => F z x)).ge

theorem choose {I : Type} [Fintype I] {Y : I → α → Z → ℝ}
    (h : ∀ i, Guard μ S (Y i) D) :
    ∃ G : α → Z → ℝ, Measurable (Function.uncurry G) ∧ (∀ z x,0 ≤ G z x) ∧
    (∀ z,∃ b : ℝ, ∀ x,G z x ≤ b) ∧
    (∀ x, Bound μ 128 (fun z => G z x) (Fintype.card I*D)) ∧
    ∀ᵐ z ∂μ, ∀ x, z ∈ S x → ∀ i, Y i z x ≤ G z x := by
  unfold Guard at h
  choose T hT hn hb hc hm using h
  refine ⟨fun z x => ∑ i,T i z x,?_,fun z x => Finset.sum_nonneg fun i _ => hn i z x,?_,?_,?_⟩
  · exact Finset.measurable_sum (f:=fun i => Function.uncurry (T i)) Finset.univ fun i _ => hT i
  · intro z
    choose b hu using fun i => hb i z
    exact ⟨∑ i,b i,fun x => Finset.sum_le_sum fun i _ => hu i x⟩
  · intro x
    simpa only [Finset.card_univ] using
      Bound.uniform_sum (T:=fun i z => T i z x) (by decide : (128:ℕ) ≠ 0)
        Finset.univ (fun i _ => hc i x)
  filter_upwards [ae_all_iff.mpr hm] with z hz
  exact fun x hx i => (hz i x hx).trans
    (Finset.single_le_sum (f:=fun i => T i z x) (fun i _ => hn i z x) (Finset.mem_univ _))

end Guard
end Critical.Tangent.Even

