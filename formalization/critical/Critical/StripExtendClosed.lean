import Critical.StripFollowing

/-! A continuation criterion which also permits a change of mesh at
the left endpoint. Only relative openness at points already reached
and closedness of the weak bounds on a single arc are used. -/
noncomputable section
namespace Critical.Trajectory
open Filter Set Metric
open scoped NNReal Topology
set_option maxHeartbeats 260000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b t : ℝ}


theorem extend_closed {U : ℝ → Prop} (hab : a ≤ b)
    (hc : IsClosed {t ∈ Icc a b | U t}) (ha : U a)
    (ho : ∀ t ∈ Icc a b, (∀ s ∈ Icc a t, U s) → ∀ᶠ s in 𝓝[Icc a b] t, U s) :
    ∀ t ∈ Icc a b, U t := by
  let T := Icc a b
  let g (z : T × T) := min (z.1:ℝ) (z.2:ℝ)
  have hg : Continuous g := by unfold g; fun_prop
  have he (x t : T) : g (x,t) ∈ T :=
    ⟨le_min x.property.1 t.property.1,(min_le_left _ _).trans x.property.2⟩
  let S := {t : T | ∀ u : T, U (g (t,u))}
  have hs : IsClosed S := by
    change IsClosed {t : T | ∀ u : T, U (g (t,u))}
    rw [setOf_forall]
    refine isClosed_iInter fun u => ?_
    have heq : {t : T | U (g (t,u))} =
        (fun t : T => g (t,u)) ⁻¹' {r ∈ Icc a b | U r} :=
      Set.ext fun t => ⟨fun h => ⟨he _ _,h⟩,fun h => h.2⟩
    rw [heq]
    exact hc.preimage (hg.comp (continuous_id.prodMk continuous_const))
  have h : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    have hu (u : T) : ∀ᶠ z in 𝓝 (t,u), U (g z) := by
      have hh : ∀ y ∈ Icc a (g (t,u)), U y := by
        intro y hy
        have hle : y ≤ t := hy.2.trans (min_le_left _ _)
        let v : T := ⟨y,hy.1,hle.trans t.property.2⟩
        simpa only [g,v,min_eq_right hle] using ht v
      have hg' : Tendsto g (𝓝 (t,u)) (𝓝[T] (g (t,u))) :=
        tendsto_nhdsWithin_iff.mpr ⟨hg.continuousAt,Eventually.of_forall fun z => he z.1 z.2⟩
      exact hg'.eventually (ho _ (he t u) hh)
    have hv := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := t)
      (P := fun x y => U (g (x,y))) (fun u _ => hu u)
    exact hv.mono fun _ hx u => hx u (mem_univ _)
  let t₀ : T := ⟨a,left_mem_Icc.mpr hab⟩
  have hn : S ≠ ∅ := by
    refine Set.nonempty_iff_ne_empty.mp ⟨t₀,?_⟩
    intro u
    simpa only [g,t₀,min_eq_left u.property.1] using ha
  letI : PreconnectedSpace T := Subtype.preconnectedSpace isPreconnected_Icc
  have hall := (isClopen_iff.mp (show IsClopen S from ⟨hs,h⟩)).resolve_left hn
  intro t ht
  let v : T := ⟨t,ht⟩
  have hh : v ∈ S := by rw [hall]; exact mem_univ _
  simpa only [g,v,min_self] using hh v

end Critical.Trajectory
