import Critical.ClockProfileContracts

/-! From the projected covariance and third cumulant to the complete backward profile. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance profileIntegratedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath

variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
variable {s : Gauge W φ m B L} {x : State} {e : TwoLoop.Endpoint}
open TwoLoop.Return
namespace Gauge

open Outer
open Trajectory (probeValue OperatorReading)
local notation "π₀" => (Seed.product P : Measure (ℕ → Ω))

variable {δ : ℝ} {rates : Contact.Rates} {tail : TailRange}


open TwoLoop.Physical


structure Integrated (s : Gauge W φ m B L) (x : State) (K N δ : ℝ) where
  visit : Visit (supply P) (fun _ : Course (Space Ω) m => True)
  source : visit.p = s.sample x
  retained : visit.Retained
  C : ℝ
  D : ℝ
  data : Trim retained (Trajectory.Body.G x) (1/(16*Real.pi^2)) C D N K δ
  interior : TwoLoop.Physical.Backward.Interior data
  slow : data.ω ≤ 1
  begin_lo : Real.log N/200 ≤ data.time 0 + L
  begin_hi : data.time 0 + L ≤ Real.log N/32

namespace Integrated
variable (p : s.Integrated x K N δ)

def finish := p.data.time p.data.n

def finalValue :=
  Real.sqrt (Trajectory.Body.G x+TwoLoop.Physical.shift p.retained
    (p.data.index p.data.n) p.finish).det /
      (d₀*p.retained.profile (p.data.index p.data.n) p.finish)

def Aligned (y : ℝ) (rates : Contact.Rates) (J : ℝ) : Prop :=
  p.visit.p.r.logPoint (p.visit.j+1) ≤ y ∧
  capAmount rates φ β J ≤ p.C/2*p.data.ω ∧ 256 ≤ p.C ∧ 2*(|rates.L| *(2*Real.pi)^2) ≤ p.C


theorem certify (h : PeelControl W φ q m 2 B J rates tail) (hb : 0 < B) (d : Family m) :
    ∀ᶠ N in atTop, ∀ {K L R δ y : ℝ} {s : Gauge W φ m B L} {x : State},
      N ≤ L → L ≤ 2*N → Trajectory.Body.Safe β J L x →
      Inward (s.sample x) P R (rates.height φ β J) → Through (s.sample x) P y R →
      ∀ p : s.Integrated x K N δ, p.Aligned y rates J →
      ∃ u : s.Trimmed x K N δ, u.Aligned y rates ∧
        u.finish = p.finish ∧ u.finalValue = p.finalValue := by
  filter_upwards [h.contracts (scope := fun _ => True) hb d,
    eventually_ge_atTop (1024:ℝ)] with N hp hN
  intro K L R δ y s x hl hu hx hi ht p ha
  obtain ⟨v,he,r,C,D,g,hf,hω,h₁,h₂⟩ := p
  obtain ⟨hy,hcap,hc,hk⟩ := ha
  have hh : v.p.i.length = L := by rw [he,s.at_length]
  have ha : AdmissibleRecord W φ q m 2 B J v.p := by rw [he]; exact s.valid hx
  have hv : ObservedRecord W φ q m 2 B J rates v.p v.j := by
    rw [← he] at hi ht
    have h₀ : withinCap v.p P (rates.height φ β J*v.p.i.variance) (v.j+1) := by
      intro k h₁ t h₂
      have hh := ht k (h₁.le.trans v.inside) t h₂
        (h₂.2.trans ((v.p.r.logPoint_mono h₁).trans hy))
      exact hh.trans_lt (mul_lt_mul_of_pos_right
        (by linarith only [hi.gap,hi.large] : 5*R < rates.height φ β J) v.p.i.variance_pos)
    exact ⟨ha,hi.reliable.2 _ v.inside.le (fun k h₁ => h₀ k (Nat.lt_succ_of_lt h₁)),h₀⟩
  have hg : matrixCube (Trajectory.Body.G x) (1/32) :=
    Trajectory.Body.cube x (hx.small.trans (one_div_le_one_div_of_le (by norm_num)
      (Real.le_sqrt_of_sq_le (by linarith only [hN,hl]))))
  have hs : v.p.a.ω = matrixSymbol (Trajectory.Body.G x) := by
    rw [he,← (values s.pos x hx.toInside).2.2]
    rfl
  have hn : v.p.N = L := by rw [he]; rfl
  have h₀ : 1/(16*Real.pi^2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith only [Real.two_le_pi]

  have hu' := hp v (hl.trans_eq hh.symm) (hh.le.trans hu) (hl.trans_eq hn.symm)
    (hn.le.trans hu) hv g h₀ hc hk hω hs (Trajectory.Body.symm x) hg hcap hf
  let p : s.Trimmed x K N δ := ⟨v,he,r,C,D,g,hu',hω,h₁,h₂⟩
  exact ⟨p,⟨hy,hc,hk⟩,rfl,rfl⟩

end Integrated
end Gauge
end Critical.Shield.Method.Vary
