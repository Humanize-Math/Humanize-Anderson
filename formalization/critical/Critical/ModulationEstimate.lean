import Critical.ModulationForm

/-! A bound for the full second cosine difference with no operator
norm estimate on the untruncated Gaussian multiplication. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Modulation
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance modFullFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance modFullTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → Op}

variable {R U : Ω → Op} {Z K : Op} {v a b d t p : ℝ}

def fullPrice (r v a b d w : ℝ) :=
  4*r^2*(1+v)*a + 4*r^2*v*(4*(d*v)) +
    4*r^2*defectPrice v a b d*(4*(w*defectPrice v a b d))

theorem trial_estimate (h : TrialBounds P N f K Z Y U r v a b)
    (k : TrialBounds P M g K Z Y U r v a b)
    (he : ∀ a b : H, ⟪N a,b⟫_ℂ = ⟪a,M b⟫_ℂ)
    (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1) (hr : 0 ≤ r)
    (hz : SmoothAt N Z r d) (hz' : SmoothAt M Z r d)
    (hR : ∀ z, SmoothAt M (R z) r C) (hc : 0 ≤ C)
    (h₁ : ∀ z, (1-K*U z)*R z = K) (h₂ : ∀ z, R z*(1-U z*K) = K)
    (hk : ∀ u v : H, ⟪u,K v⟫_ℂ = ⟪K u,v⟫_ℂ)
    (hy : ∀ z, ∀ u v : H, ⟪u,Y z v⟫_ℂ = ⟪Y z u,v⟫_ℂ)
    (hu : ∀ z, ∀ u v : H, ⟪u,U z v⟫_ℂ = ⟪U z u,v⟫_ℂ) :
    Majorized P (fun z => secondPair N M 1
      (U z+U z*R z*U z-Born.polynomial K (Y z) Z) f g) (fullPrice r v a b d C) := by
  obtain ⟨hl,hd⟩ := h.prices hf hr hz
  obtain ⟨_,hd'⟩ := k.prices hg hr hz'
  have hm := k.wave.left (X := fun _ => Z) (fun _ => hz') hr ((norm_nonneg _).trans hz.zero)
  have hi := hd'.left hR hr hc
  have hh := ((hl.cost k.insertion he).sub (h.wave.cost hm he)).add (hd.cost hi he)
  have eq (z) := split_pair (M := M) (N := N) (D := Z) (h₁ z) (h₂ z) hk (hy z) (hu z) f g
  simp_rw [eq]
  exact hh

end Critical.Trajectory.FirstContact.Outer.Modulation
