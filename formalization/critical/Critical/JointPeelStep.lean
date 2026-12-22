import Critical.JointPeelResidual

/-! A non-circular interface for propagation along the mesh. Only
strictly earlier arcs enter the history. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source


namespace PointCut

variable {j : ℕ} {D K : ℝ}

structure Past (a : Course (Space Ω) m) (P : ProbabilityMeasure Ω) (j : ℕ)
    (rates : Contact.Rates) (e : TailRange) (K : ℝ) : Prop where
  orders : Earlier a P j rates
  peel : ∀ i < j, ∀ y ∈ a.r.arc i, PeelPoints a P i y e.f e.z K e.c

theorem shrink {x f Z c : ℝ} (h : PeelPoints a P j x f Z K c) (hd : D ≤ K) :
    PeelPoints a P j x f Z D c := by
  intro z hz u v hs
  exact h z hz u v (hs.trans (mul_le_mul_of_nonneg_right hd (by positivity)))

theorem Past.shrink (h : Past a P j rates e K) (hd : D ≤ K) :
    Past a P j rates e D :=
  ⟨h.orders,fun i hi y hy => PointCut.shrink (h.peel i hi y hy) hd⟩

def FirstStep (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ)
    (rates : Contact.Rates) (e : TailRange) : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ᶠ N in atTop, ∀ (a : Course (Space Ω) m), a.i.length = N →
    AdmissibleRecord W φ q m L B J a →
    let g := coupling a.i.strength a.i.ε
    let A := rates.height φ β J * g^2
    ∀ j ≤ a.r.k, ∀ x ∈ a.r.arc j, nearCap a P A g j x → priorSafe a P j →
      Past a P j rates e D →
      (∀ y ∈ a.r.arc j, y ≤ x → FirstAt a P j y → PeelPoints a P j y e.f e.z D e.c) →
      FirstAt a P j x

def PointStep (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ)
    (rates : Contact.Rates) (e : TailRange) : Prop :=
  ∀ K > 0, ∀ᶠ N in atTop, ∀ (a : Course (Space Ω) m), a.i.length = N →
    AdmissibleRecord W φ q m L B J a →
    let g := coupling a.i.strength a.i.ε
    let A := rates.height φ β J * g^2
    ∀ j ≤ a.r.k, ∀ x ∈ a.r.arc j, nearCap a P A g j x → priorSafe a P j →
      Past a P j rates e K → FirstAt a P j x → PeelPoints a P j x e.f e.z K e.c

def NonlinearStep (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ)
    (rates : Contact.Rates) (e : TailRange) (d : ℝ) : Prop :=
  ∀ K > 0, ∀ᶠ N in atTop, ∀ (a : Course (Space Ω) m), a.i.length = N →
    AdmissibleRecord W φ q m L B J a →
    let g := coupling a.i.strength a.i.ε
    let A := rates.height φ β J * g^2
    ∀ j ≤ a.r.k, ∀ x ∈ a.r.arc j, nearCap a P A g j x → priorSafe a P j →
      Past a P j rates e K → FirstAt a P j x →
      ∀ s : PointCut a j x, s.Remainder W φ e.f e.z K d

theorem point_step (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ) (rates : Contact.Rates)
    (hm : MovingProbes m) {d : ℝ} (hd : 0 < d) :
    ∃ c : ℝ, 0 < c ∧ ∀ e : TailRange, e.z ≤ 1 → e.c ≤ c →
      NonlinearStep W φ m L B J rates e d → PointStep W φ m L B J rates e := by
  obtain ⟨c,hc,h⟩ := peel W φ m L B J rates hm hd
  refine ⟨c,hc,?_⟩
  intro e hu he hn K hK
  filter_upwards [h e.strength hK.le,hn K hK,eventually_ge_atTop (2:ℝ)] with N hp hr hN
  intro a ha ho g A j hj x hx hcap hsafe past first
  obtain ⟨s⟩ := exists_cut (a := a) (ha ▸ hN) hj hx
  have hh := hp ha ho hj hsafe past.orders hx first hu s
    (hr a ha ho j hj x hx hcap hsafe past first s)
  intro z hz u v hs
  exact (hh z hz u v hs).trans (Real.exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he a.i.length_pos.le)
      (sq_nonneg _))))

end PointCut
end Critical.Shield.Method

