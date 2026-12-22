import Critical.AnnulusShiftLaw

noncomputable section
namespace Critical.Tangent.Cylindrical
open TopologicalSpace Set Filter Topology MeasureTheory
open scoped NNReal
set_option maxHeartbeats 230000



variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [SeparableSpace F]

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F]
  {ν : Measure E} [IsFiniteMeasure ν] {u v : E} {C : ℝ≥0} {f : E → F}


def trial (f : E → F) (x : E) (t : ℝ) (u : E) := t⁻¹ • (f (x+t • u)-f x)

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    [SeparableSpace F] [SecondCountableTopology E] [FiniteDimensional ℝ F] in
theorem trial_lip (hf : LipschitzWith C f) (x : E) {t : ℝ} (ht : t ≠ 0) (u v : E) :
    dist (trial f x t u) (trial f x t v) ≤ C * dist u v := by
  rw [dist_eq_norm,trial,trial,← smul_sub,sub_sub_sub_cancel_right,norm_smul,norm_inv,
    inv_mul_le_iff₀ (norm_pos_iff.mpr ht)]
  exact (hf.norm_sub_le _ _).trans_eq (by
    rw [add_sub_add_left_eq_sub,← smul_sub,norm_smul,dist_eq_norm]
    ring)

def Rich (ν : Measure E) : Prop :=
  ∃ d : ℕ → E, DenseRange d ∧ ∀ n, Allowed ν (d n)

def LinearAt (f : E → F) (x : E) : Prop :=
  (∀ u, HasLineDerivAt ℝ f (lineDeriv ℝ f x u) x u) ∧
  ∀ u v, lineDeriv ℝ f x (u+v) = lineDeriv ℝ f x u + lineDeriv ℝ f x v

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    [SeparableSpace F] [SecondCountableTopology E] [FiniteDimensional ℝ F] in
theorem direction_lip {x : E} (hf : LipschitzWith C f)
    (ht : ∀ u, HasLineDerivAt ℝ f (lineDeriv ℝ f x u) x u) :
    LipschitzWith C (lineDeriv ℝ f x) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  refine limit_gap (f:=trial f x) ?_
    (ht u).tendsto_slope_zero (ht v).tendsto_slope_zero
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact trial_lip hf x ht u v

theorem Rich.linear (h : Rich ν) (hf : LipschitzWith C f) : ∀ᵐ x ∂ν, LinearAt f x := by
  obtain ⟨d,hd,hh⟩ := h
  filter_upwards [ae_all_iff.mpr (fun n => (hh n).direction hf),
    ae_all_iff.mpr (fun n => ae_all_iff.mpr (fun j => (hh n).additivity (hh j) hf))] with x ht hu
  have he (u : E) : HasLineDerivAt ℝ f (lineDeriv ℝ f x u) x u := by
    have hg : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ v w, dist (trial f x t v) (trial f x t w) ≤ C * dist v w :=
      (eventually_mem_nhdsWithin.mono fun _ hr => trial_lip hf x hr)
    obtain ⟨y,hy⟩ := extend_limits C.property hg hd (by
      rintro _ ⟨n,rfl⟩
      exact ⟨_,(ht n).tendsto_slope_zero⟩) u
    have ha : HasLineDerivAt ℝ f y x u := hasLineDerivAt_iff_tendsto_slope_zero.mpr hy
    rwa [ha.lineDeriv]
  refine ⟨he,?_⟩
  have hc := (direction_lip hf he).continuous
  intro u v
  refine hd.induction_on (p:=fun w => lineDeriv ℝ f x (w+v) =
    lineDeriv ℝ f x w + lineDeriv ℝ f x v) u
    (isClosed_eq (hc.comp (continuous_id.add continuous_const)) (hc.add continuous_const)) ?_
  intro n
  exact hd.induction_on (p:=fun w => lineDeriv ℝ f x (d n+w) =
    lineDeriv ℝ f x (d n) + lineDeriv ℝ f x w) v
    (isClosed_eq (hc.comp (continuous_const.add continuous_id)) (continuous_const.add hc))
    (fun j => (hu n j).symm)

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    [SeparableSpace F] [SecondCountableTopology E] [FiniteDimensional ℝ F] in
def LinearAt.response {x : E} (h : LinearAt f x) (hf : LipschitzWith C f) : E →L[ℝ] F where
  toFun := lineDeriv ℝ f x
  map_add' := h.2
  map_smul' _ _ := lineDeriv_smul
  cont := (direction_lip hf h.1).continuous

end Critical.Tangent.Cylindrical
