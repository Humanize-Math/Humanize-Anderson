import Critical.TransitPacking
import Critical.AlarmMorreyPast
import Critical.DecayFlow

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Collar
open scoped FixedMass ComplexConjugate InnerProductSpace Topology ContinuousMap
local instance transitEndLowerInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000
local notation "ν₀" => (volume : Measure UnitTorus)


open Alarm

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {p : Course (Space Ω) m}

/-- At the last full radius the insertion is positive.  The lower bound
on the preceding stage therefore extends to the terminal sample, even
at times strictly below the first mesh point. -/
theorem end_lower (h : p.Origin W φ L B) (hk : 0 < p.r.k) (ω : Space Ω)
    (hn : Screen.Near p.a (10*q.setup.δ)) {s : ℝ} (hs : 0 < s) (hu : s ≤ p.r.t p.r.k) :
    Screen.Lower Screen.iso (Screen.form ((p.pre p.r.k).A ω)) s (5*q.setup.δ) := by
  have hh : s ≤ p.r.t (p.r.k-1+1) := by rwa [Nat.sub_add_cancel hk]
  have h₀ := h.preceding ω (p.r.k-1) (Nat.sub_lt hk Nat.one_pos) hs hh
  have ht : 0 < 10*q.setup.δ := by have := q.setup.pos; positivity
  have hd : 10*q.setup.δ ≤ 1 := by linarith only [q.setup.small]
  obtain ⟨N,i,c,x,G,hG,hn',r,fit,start,hp,hm,_,rfl⟩ := h
  let d := sample φ (Seed.copy W 0) B i c (matrixKinetic G hG)
  let a := matrixHeat G hG
  let f := (m.rule W r a ⌊i.length⌋₊).flow r hn' d
  let run := f.run d ω hp (start.clipped hm _ _) start.good
    (m.geometry W r hG hn' d fit rfl (seed_commutes φ (Seed.copy W 0) B i c _) ω)
  intro u
  have hh' : Screen.level a (Screen.form (((f.layer d r.k).start).A ω)) s u ≥
      10*q.setup.δ/s*Screen.mass u := (h₀ u).trans
    (add_le_add (run.evolution.increase (Nat.sub_le r.k 1) le_rfl u) le_rfl)
  rw [Screen.level,Screen.corr_iso hs,show 5*q.setup.δ = 10*q.setup.δ/2 by ring]
  exact hn.half ht hd hs _ hh'

end Critical.Shield.Method
