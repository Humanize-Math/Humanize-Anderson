import Critical.StripMass

/-! The physical tests are closed on a time interval. The clock
denominator stays nonzero as a consequence of the strength bounds. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open Filter Set Trajectory.Body
open scoped Topology
set_option maxHeartbeats 320000

local notation "State" => Trajectory.Body
variable {β J N M : ℝ} {x : State} {f : ℝ → State} {D : Set ℝ}


theorem Loose.safe (h : Loose β (J/2) N x) (hj : 0 < J) :
    Trajectory.Body.Safe β J N x := by
  have hg : x.2.1 ≠ 0 := by
    intro he
    have hh := h.strength.1
    rw [he,zero_mul] at hh
    exact (not_le.mpr Real.pi_pos) hh
  exact ⟨h.toInside,h.bound.trans_lt (div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_right (by linarith only [hj]) (sq_pos_of_ne_zero hg))
    (sq_pos_of_pos (Real.exp_pos _))),h.clock,h.small⟩

private theorem closed_and {P : ℝ → Prop} (hd : IsClosed D) {u v : ℝ → ℝ}
    (hu : ContinuousOn u D) (hv : ContinuousOn v D)
    (h : ∀ t ∈ D, P t ↔ u t ≤ v t) : IsClosed {t ∈ D | P t} := by
  have he : {t ∈ D | P t} = Subtype.val '' {t : D | u t ≤ v t} := by
    ext t
    exact ⟨fun h' => ⟨⟨t,h'.1⟩,(h t h'.1).mp h'.2,rfl⟩,by
      rintro ⟨w,hw,rfl⟩
      exact ⟨w.property,(h _ w.property).mpr hw⟩⟩
  rw [he]
  exact hd.isClosedMap_subtype_val _ (isClosed_le (continuousOn_iff_continuous_restrict.mp hu)
    (continuousOn_iff_continuous_restrict.mp hv))

theorem loose_closed (β J : ℝ) (hd : IsClosed D) (hf : ContinuousOn f D)
    (hp : ∀ t ∈ D, 0 < -t) : IsClosed {t ∈ D | Loose β J (-t) (f t)} := by
  have hm : ContinuousOn (fun t : ℝ => -t) D := continuousOn_id.neg
  have ha := hf.snd.fst.mul hm.sqrt
  let V := {t ∈ D | Inside (-t) (f t)}
  have hc : IsClosed V := by
    have h₀ := closed_and (P := fun t => Real.pi ≤ (f t).2.1 * Real.sqrt (-t)) hd
      (continuousOn_const (c := Real.pi)) ha (fun _ _ => Iff.rfl)
    have h₁ := closed_and (P := fun t => (f t).2.1 * Real.sqrt (-t) ≤ 2*Real.pi) hd
      ha (continuousOn_const (c := 2*Real.pi)) (fun _ _ => Iff.rfl)
    have h₂ := closed_and (P := fun t => |(f t).1| ≤ 2*Real.exp (2*(-t))) hd
      hf.fst.abs ((continuousOn_const (c := (2:ℝ))).mul (((continuousOn_const (c := (2:ℝ))).mul hm).rexp)) (fun _ _ => Iff.rfl)
    have h₃ := closed_and (P := fun t => ‖kinetic (f t)‖ ≤ 1/8) hd
      (kinetic.continuous.comp_continuousOn hf).norm (continuousOn_const (c := (1:ℝ)/8))
      (fun _ _ => Iff.rfl)
    convert ((h₀.inter h₁).inter (h₂.inter h₃)) using 1
    ext t
    exact ⟨fun h => ⟨⟨⟨h.1,h.2.strength.1⟩,h.1,h.2.strength.2⟩,
      ⟨h.1,h.2.mass⟩,h.1,h.2.matrix⟩,
      fun h => ⟨h.1.1.1,⟨⟨h.1.1.2,h.1.2.2⟩,h.2.1.2,h.2.2.2⟩⟩⟩
  have hsub : V ⊆ D := fun _ h => h.1
  have hg (t) (ht : t ∈ V) : (f t).2.1 ≠ 0 := by
    intro he
    have hh := ht.2.strength.1
    rw [he,zero_mul] at hh
    exact (not_le.mpr Real.pi_pos) hh
  have hG : Continuous G := continuous_matrix (fun i j => continuous_G i j)
  have hc' : ContinuousOn (fun t => |Trajectory.Body.clock (f t)/(-t)-1|) V := by
    have hdet := hG.matrix_det.sqrt.comp_continuousOn (hf.mono hsub)
    have hz := (continuousOn_const (c := 2*Real.pi^2)).div ((hf.mono hsub).snd.fst.pow 2)
      (fun t ht => pow_ne_zero 2 (hg t ht))
    exact ((((hz.mul hdet).div (hm.mono hsub) (fun t ht => (hp t ht.1).ne')).sub
      continuousOn_const)).abs
  have he₀ := closed_and (P := fun t => |(f t).1-1| ≤ J*(f t).2.1^2/(Real.exp (-(-t)))^2)
    hc (((hf.mono hsub).fst.sub continuousOn_const).abs)
    (((continuousOn_const (c := J)).mul ((hf.mono hsub).snd.fst.pow 2)).div ((hm.mono hsub).neg.rexp.pow 2)
      (fun _ _ => pow_ne_zero 2 (Real.exp_pos _).ne')) (fun _ _ => Iff.rfl)
  have he₁ := closed_and (P := fun t => |Trajectory.Body.clock (f t)/(-t)-1| ≤ 2*β/1000)
    hc hc' (continuousOn_const (c := 2*β/1000)) (fun _ _ => Iff.rfl)
  have he₂ := closed_and (P := fun t => ‖kinetic (f t)‖ ≤ 1/Real.sqrt (-t))
    hc (kinetic.continuous.comp_continuousOn (hf.mono hsub)).norm
    ((continuousOn_const (c := (1:ℝ))).div (hm.mono hsub).sqrt
      (fun t ht => (Real.sqrt_pos.mpr (hp t ht.1)).ne')) (fun _ _ => Iff.rfl)
  convert (he₀.inter (he₁.inter he₂)) using 1
  ext t
  exact ⟨fun h => ⟨⟨⟨h.1,h.2.toInside⟩,h.2.bound⟩,⟨⟨h.1,h.2.toInside⟩,h.2.clock⟩,
    ⟨h.1,h.2.toInside⟩,h.2.small⟩,
    fun h => ⟨h.1.1.1,⟨h.1.1.2,h.1.2,h.2.1.2,h.2.2.2⟩⟩⟩

end Critical.Shield.Method.Vary
