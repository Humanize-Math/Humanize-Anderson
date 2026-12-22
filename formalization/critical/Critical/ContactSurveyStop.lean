import Critical.ContactSurvey

/-! Earliest-hit reduction on the actual mass process. The charge at
an outgoing face uses the decision just made, never a later one. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)

open Alarm


namespace Survey
variable {W φ q m} (d : Survey W φ q m L B)

theorem encounters (hT : TalentiSharpSobolev4) :
    ∀ᶠ N in atTop, ∀ (p : Record.Point N L) (K : ℝ),
      d.Reached K p → m.Encounter W φ q B K p := by
  obtain ⟨T,ht⟩ := d.tests.uniform hT d.high d.lower d.small
  filter_upwards [eventually_ge_atTop T] with N hN
  rintro p K ⟨hx,r,A,he⟩
  let x := p.i.y*Real.sqrt p.G.det/p.i.length - 1
  by_cases hu : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i ∧
      Fits q.setup N ⌊p.i.length⌋₊ m.width.B ∧ Principal p.kinetic ∧ β ≤ 10*q.δ
  · obtain ⟨h,fit,hp,hd⟩ := hu
    obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := he h fit hp hd
    have hc := m.track_continuous W φ q p r h fit hp hd
    obtain ⟨j,t,hh⟩ := h₁.earliest hc
    let u := r.onArc hh.stop hh.inside
    let a := Alarm.physical W φ m (L+1) B N p.i p.c x (matrixCube_of_upper p.symm p.cube)
      h.good.2.1.1 r
    have ha : a.Origin W φ (L+1) B :=
      ⟨N,p.i,p.c,x,p.G,matrixCube_of_upper p.symm p.cube,h.good.2.1.1,r,fit,h,hp,
        point_mass p.size.length p.mass,hx,rfl⟩
    have hb (i : ℕ) (hi : i < j) : r.Below (m.track W φ q p r h) A (i+1) :=
      fun l hl => hh.earlier l (lt_of_lt_of_le hl hi)
    have hw := ht a ha (hN.trans_eq p.size.length.symm) j hh.stop
      (fun i hi => h₂ i (hi.trans_le hh.stop) (hb i hi))
    have hz := hh.height (hc j hh.stop) h₀ (sq_nonneg p.g) (by
      intro i hij
      subst j
      exact h₃ i hh.stop (hb i (Nat.lt_succ_self _)) hw)
    obtain ⟨hv⟩ := h₄ j hh.stop t hh.inside hh.earlier hh.current hz hw
    have hs := hh.hit
    rw [m.track_value W φ q p r h fit hp hd hh.stop hh.inside] at hs
    refine ⟨r,u,x,hx,fun _ _ _ _ => ?_⟩
    exact ⟨fun i hi => (hw i hi).safe,
      m.stopped_interior W φ q p r h u fit hp hd (hv.integrals hs)⟩
  · exact ⟨r,r.onArc (Nat.zero_le _) (r.arc_left 0),x,hx,
      fun h fit hp hd => (hu ⟨h,fit,hp,hd⟩).elim⟩

end Survey
end Critical.Shield.Method
