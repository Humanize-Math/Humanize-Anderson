import PaperAlignment.RulesField

noncomputable section
namespace Critical.Trajectory.Rules.PaperField
open Filter Set Topology Lifts Chart
open scoped ENNReal ContDiff
set_option maxHeartbeats 630000

variable {r : Rules} {N η a b V : ℝ} {n : ℕ} (w : PaperField r N n η)
    {X : Type*} [PseudoMetricSpace X] {F : StripPoint → X} {p : StripPoint}

theorem formula (hp : 0 < p.2.1.2.1) {v : Body}
    (hu : w.velocity p = physicalSpeed (Real.sqrt p.2.1.2.1) v)
    {t : ℝ} {γ : ℝ → StripPoint} (h : HasDerivAt γ (direction (w.velocity p)) t)
    (ht : γ t = p) :
    HasDerivAt (fromPaper ∘ γ) (-direction v) t := by
  subst p
  have hh := ((fromPaper_smooth hp).differentiableAt (by simp)).hasFDerivAt
  have hl := fromPaper_line hp v
  rw [← hu] at hl
  have ha : HasDerivAt (fun s : ℝ => γ t + s • direction (w.velocity (γ t)))
      (direction (w.velocity (γ t))) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const
      (direction (w.velocity (γ t)))).const_add (γ t)
  have he := hh.comp_hasDerivAt t h
  have hh' : HasFDerivAt fromPaper (fderiv ℝ fromPaper (γ t))
      (γ t + (0:ℝ) • direction (w.velocity (γ t))) := by simpa using hh
  have hline : HasDerivAt (fromPaper ∘ (fun s : ℝ => γ t + s • direction (w.velocity (γ t))))
      ((fderiv ℝ fromPaper (γ t)) (direction (w.velocity (γ t)))) 0 :=
    HasFDerivAt.comp_hasDerivAt 0 hh' ha
  rwa [hline.unique hl] at he

def Region (r : Rules) (N : ℝ) (n : ℕ) (η : ℝ) (p : StripPoint) : Prop :=
  fromPaper p ∈ r.domain N n ∧ η ≤ (fromPaper p).2.1.2.1 ∧ 0 < p.2.1.2.1

def Controls (D : StripPoint → Prop) (F : StripPoint → X) (V : ℝ) : Prop :=
  (∀ p, D p → Filter.limsup (fun u : ℝ => dist (F (fromPaper (p+u • direction
    (w.velocity p)))) (F (fromPaper p)) / |u|) (𝓝[≠] 0) ≤ V) ∧
  ∀ {a b : ℝ} (γ : ℝ → StripPoint), (∀ t ∈ Icc a b, D (γ t)) →
    (∀ t ∈ Icc a b, HasDerivAt γ (direction (w.velocity (γ t))) t) →
    eVariationOn (F ∘ (fromPaper ∘ γ)) (Icc a b) ≤ ENNReal.ofReal (V*(b-a))

theorem controls {D : StripPoint → Prop} (hv : 0 ≤ V)
    (hd : ∀ p, D p → Region r N n η p)
    (hl : ∀ p, D p → NearLip F (fromPaper p))
    (hr : ∀ p, D p → ∀ v ∈ (r.tests N n).good (fromPaper p),
      LocalRay F (fromPaper p) (direction v) V) : w.Controls D F V := by
  constructor
  · intro p h
    obtain ⟨h₁,h₂,h₃⟩ := hd _ h
    exact w.point h₁ h₂ h₃ (hl _ h) (hr _ h)
  intro a b γ hγ h
  have hx (t) (ht : t ∈ Icc a b) :
      ∃ v ∈ (r.tests N n).good (fromPaper (γ t)),
        HasDerivAt (fromPaper ∘ γ) (-direction v) t := by
    obtain ⟨h₁,h₂,h₃⟩ := hd _ (hγ t ht)
    obtain ⟨v,hv,hu,_⟩ := w.match_direction h₁ h₂ h₃
    exact ⟨v,hv,w.formula h₃ hu (h t ht) rfl⟩
  choose v hboth using hx
  let d (t : ℝ) := if ht : t ∈ Icc a b then -direction (v t ht) else 0
  have hder (t) (ht : t ∈ Icc a b) : HasDerivAt (fromPaper ∘ γ) (d t) t := by
    rw [show d t = -direction (v t ht) from dif_pos ht]
    exact (hboth t ht).2
  apply Slow.total_variation _ hv
  refine slow_of_rays hder (fun t ht => hl _ (hγ t ht)) ?_
  intro t ht
  have hu := Ico_subset_Icc_self ht
  rw [show d t = -direction (v t hu) from dif_pos hu]
  exact (hr _ (hγ t hu) _ (hboth t hu).1).backward.ray

end Critical.Trajectory.Rules.PaperField
