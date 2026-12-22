import Critical.TransitKeep
import Critical.TransitFirst

/-! Sweeping the continuous family of shots at a single gauge.
The following shot is used only on the central trajectory. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitSustainInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 670000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath

open Critical.Shooting
variable {i : Cutoff} {k n : ℕ} {b : MassBox φ} {t : Launch W i b}
  {A R U : ℝ}

def Gauge.Sustains (s : Gauge W φ m B N) (J R A : ℝ) :=
  ∀ f : ℝ → State, ContinuousOn f (Icc 0 1) →
    (∀ t ∈ Icc (0:ℝ) 1, Trajectory.Body.Safe β J N (f t)) →
    Through (s.sample (f 0)) P (-β*N) R →
    |terminalValue (s.sample (f 0)) P| ≤ 17/20*R →
    (∀ t ∈ Icc (0:ℝ) 1, |s.mark (f t)-s.mark (f 0)| ≤ 1) →
    |reading (s.sample (f 1)) P R A| ≤ R

theorem Gauge.Sustains.shift {s : Gauge W φ m B N} (h : s.Sustains J R A)
    {g : ℝ → State} {c : ℝ} (hg : Continuous g)
    (hi : Interior (s.sample (g c)) P R (reading (s.sample (g c)) P R A))
    (h₀ : |reading (s.sample (g c)) P R A| ≤ 17/20*R)
    (hs : ∀ a : ℝ, |a| ≤ U → Trajectory.Body.Safe β J N (g (c+i.width*a)))
    (hm : ∀ a : ℝ, |a| ≤ U → |s.mark (g (c+i.width*a))-s.mark (g c)| ≤ 1) :
    ∀ a : ℝ, |a| ≤ U → |reading (s.sample (g (c+i.width*a))) P R A| ≤ R := by
  intro a ha
  have hh (t) (ht : t ∈ Icc (0:ℝ) 1) : |t*a| ≤ U := by
    rw [abs_mul,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans ha
  have he := h (fun t => g (c+i.width*(t*a))) (by fun_prop)
    (fun t ht => hs _ (hh t ht))
  simp only [zero_mul,mul_zero,add_zero,one_mul] at he
  exact he (fun j hj u hu _ => (hi.bound j hj u hu).le) (by rwa [← hi.actual])
    (fun t ht => hm _ (hh t ht))

namespace Descent
variable {p : Descent W φ m B i k}

theorem Step.shift (h : p.Step t J A)
    (hl : 1 ≤ i.length) (hv : k < i.last) (hA : 6*b.B ≤ A)
    (hb : 2*β ≤ 1) (ht : 30/β ≤ scale k) (hr : Control W φ m 2 B J b.B A k)
    (hist : (t.plan p.observations A k).History b (Seed.copy W 0) i)
    (hs : 100*b.B ≤ b.value (Seed.copy W 0) i (b.ends i).1 ∧
       100*b.B ≤ -b.value (Seed.copy W 0) i (b.ends i).2)
    (hn : n+1 < i.last+1-k) (hw : (p.gauge n (by omega)).Sustains J b.B A) :
    let x := t.plan p.observations A k
    let g := p.body (n+1)
    let w := p.gauge n (by omega)
    (∀ a : ℝ, |a| ≤ U → Trajectory.Body.Safe β J (i.stopLength (n+1)) (g (x.base+i.width*a))) →
    (∀ a : ℝ, |a| ≤ U → |w.mark (g (x.base+i.width*a))-w.mark (g x.base)| ≤ 1) →
      ∀ a : ℝ, |a| ≤ U → |x.F (n+1) (x.base+i.width*a)| ≤ b.B := by
  intro x g w hs' hm a ha
  have hj : n < i.last+1-k := by omega
  have hin := (h.passages.base hl hv hA hb ht hr hs).2 n hj
  have hc : |reading (p.observations n x.base) P b.B A| ≤ 17/20*b.B :=
    hist.inset hs (n := n+1) hn
  change |reading (p.observations n (x.base+i.width*a)) P b.B A| ≤ b.B
  change Interior (p.observations n x.base) P b.B (reading (p.observations n x.base) P b.B A) at hin
  rw [p.at_step hj] at hc hin ⊢
  exact hw.shift (c:=x.base) (i:=i) (p.continuous (n+1)) hin hc hs' hm a ha

end Descent
end Critical.Shield.Method.Vary
