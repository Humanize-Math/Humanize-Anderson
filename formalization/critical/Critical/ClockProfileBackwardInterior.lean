import Critical.ClockProfileBackwardReady

/-! The three connected contractions follow from the observed covariance, its projected join and the cubic term. -/
noncomputable section
namespace Critical.TwoLoop.Physical
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 550000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {β : ℝ} {s : Setup β} {m : Method s} {valid : Course Z m → Prop}
    {v : Visit μ valid} (r : v.Retained) (j : ℕ)




variable {r j} {G : KineticMatrix} {i C D N K δ l u ω a d : ℝ}




open Return.Difference


variable {t : ℝ}



namespace Backward


variable {S b q J₀ U₀ E : ℝ}


variable {ε R v₀ H : ℝ}


variable {c : ℝ}




def Interior (p : Trim r G i C D N K δ) : Prop :=
  p.u ≤ r.logRadius (r.k+1) ∧
  ∀ j ≤ r.k, ∀ t ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
    t ∈ Icc (p.time 0) p.u →
    Tests r j G i C (N^(1/16:ℝ)) p.ω p.l p.u t

variable [IsProbabilityMeasure μ]

theorem Ready.window (p : Trim r G i C D N K δ)
    (h : Ready r G i C N (N^(1/16:ℝ)) p.ω) (hf : Interior p) :
    Window (fun j => scalar r j G i) r.logRadius r.k C (N^(1/16:ℝ)) p.ω p.l p.u
      (p.time 0) (Budget N (N^(1/16:ℝ))) := by
  have hc : 0 < N^(1/16:ℝ) := by linarith only [h.large]
  refine ⟨hc,by linarith only [h.constant],h.rate,h.slow,hf.1,r.ordered,?_,
    by unfold Budget; positivity,jump_amount h.large h.size h.count,
    fun _ hj => h.jump hj,fun _ hj ht => h.terminal hj ht⟩
  intro j hj t d ht hd ha hu _
  exact h.equation hj ht hd fun x hx =>
    hf.2 j hj x (Icc_subset_Icc ht hd hx) (Icc_subset_Icc ha hu hx)

theorem Ready.contracts (p : Trim r G i C D N K δ)
    (h : Ready r G i C N (N^(1/16:ℝ)) p.ω) (hf : Interior p) :
    p.Contracts := by
  intro j hj t ht
  have hs : t ∈ Icc (p.time 0) p.u :=
    ⟨(p.ordered (Nat.zero_le _)).trans ht.1,(p.limits hj ht).2⟩
  have he := p.subarc ht
  have hw := (h.window p hf).bound _ (p.prior j) t he hs
  obtain ⟨hb,_,hi⟩ := h.powers _ (p.prior j) t he
  rw [scalar_eq hb] at hw
  obtain ⟨h₁,h₂,_⟩ := hf.2 _ (p.prior j) t he hs
  have h₃ : 1 ≤ N^(1/16:ℝ) := by linarith only [h.large]
  exact ⟨h₁,hw.trans (mul_le_mul_of_nonneg_left (covered h₃ hb hi)
    (zero_le_one.trans p.unit)),h₂⟩

end Backward
end Critical.TwoLoop.Physical
