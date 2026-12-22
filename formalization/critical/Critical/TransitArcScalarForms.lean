import Critical.TransitArcScalarRepresent

noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology Function
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate Classical
set_option maxHeartbeats 480000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}
variable {ι : Type} {A : ι → Ω → ℝ} {U : ι → ℝ → Random Ω}
    {F : ι → I → Random Ω}


namespace Ordered
open Warm (Tap Represent KernelRow Line)
variable [IsFiniteMeasure μ]

variable [Fintype ι] [DecidableEq ι]
variable {X : Tap → Slot Ω}

/-- Separately represented functions on the space of heat measurements. -/
def Separate (F : (ι → Tap) → ℂ) : Prop :=
  ∀ (i : ι) (v : ι → Tap),
    Represent (E:=Warm.Fiber) (fun u : Tap => F (update v i u))

omit [Fintype ι] in
theorem map_update {α β : Type} (f : α → β) (v : ι → α) (i : ι) (u : α) :
    (fun j => f (update v i u j)) = update (fun j => f (v j)) i (f u) := by
  ext j
  by_cases hj : j = i
  · subst j; rw [update_self,update_self]
  rw [update_of_ne hj,update_of_ne hj]

theorem plain_separate (h : Line (E:=Warm.Fiber) μ X) :
    Separate (fun v : ι → Tap => raw μ (fun j => X (v j))) := by
  intro i v
  simp only [raw,map_update (fun u => (X u).value)]
  exact raw_rep (X:=fun j => (X (v j)).value) i h.top (fun j => (h.evaluate _).bounded)

theorem marked_separate (h : Line (E:=Warm.Fiber) μ X) (l : ι) :
    Separate (fun v : ι → Tap => markedAt μ (fun j => X (v j)) l) := by
  intro i v
  let f := fun j u => if j = l then (X u).tangent else (X u).value
  have he (u : Tap) : (fun j => f j (update v i u j)) =
      update (fun j => f j (v j)) i (f i u) := by
    funext j
    by_cases hj : j = i
    · subst j; rw [update_self,update_self]
    rw [update_of_ne hj,update_of_ne hj]
  change Represent (E:=Warm.Fiber) (fun u : Tap =>
    uvOrderedCumulant μ (fun j => f j (update v i u j)))
  simp_rw [he]
  by_cases hi : i = l
  · subst i
    have hu (u : Tap) : update (fun j => f j (v j)) l (f l u) =
        update (fun j => (X (v j)).value) l (X u).tangent := by
      funext j
      by_cases hj : j = l
      · subst j; simp [f]
      simp only [update_of_ne hj,f,if_neg hj]
    simp_rw [hu]
    exact slot_rep l h.one (fun j => (h.evaluate _).bounded)
  have hk (u : Tap) : f i u = (X u).value := if_neg hi
  simp_rw [hk]
  apply off_rep i l h.top
  · intro j
    unfold f
    split
    · exact memLp_one_iff_integrable.mpr (h.evaluate _).finite
    exact (h.evaluate _).bounded.mono_exponent le_top
  intro j hj
  simp only [f,if_neg hj]
  exact (h.evaluate _).bounded

end Ordered
end Critical.Tangent.Cubic
