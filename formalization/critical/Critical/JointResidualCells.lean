import Critical.JointResidualBernstein
import Critical.JointResidualStep

/-! The finite-cell estimates imply the fluctuation estimate.
The exceptional initial clipping event may be handled separately. -/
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
open Set OffBall

theorem charge_cell (P : ProbabilityMeasure Ω) (m : Method q.setup)
    {C f d : ℝ} (hc : 0 < C) (hf : 0 < f) (hd : 0 < d) (k r : ℕ) :
    ∃ η > 0, ∀ᶠ N in atTop, ∀ {a : Course (Space Ω) m}, a.i.length = N →
      ∀ {j}, j ≤ a.r.k → ∀ {x}, x ∈ a.r.arc j → ∀ s : PointCut a j x,
      ∀ {z}, roughThreshold f N 4 ≤ z → z ≤ η → z ≤ 1 →
      ∀ {i}, i ∈ Finset.Ico s.first (j+1) →
      ∀ {X : Space Ω → ℝ}, CellsAt (supply P) N (ratioAt a j x i) z C k r X →
      (supply P).real {ω | z/16*fraction j i < |X ω|} ≤ 4*Real.exp (-(2*d*N*z^2)) := by
  have hj' : 0 < 2*d := by positivity
  obtain ⟨η,hη,h⟩ := scale_small (A := countFactor q * 2)
    (Colored.coeff_pos hc hj').le hf k r
  refine ⟨η,hη,?_⟩
  filter_upwards [h,cells_tail (μ := supply P) hc hj' hf,eventually_ge_atTop (1:ℝ)]
    with N hn hb hN
  intro a ha j hj x hx s z hz hs hu i hi X H
  subst N
  obtain ⟨hp,hq,hl,hr⟩ := s.ratioAt_bounds hN hj hx hi
  have hi' := Nat.le_of_lt_succ (Finset.mem_Ico.mp hi).2
  have hh : 0 ≤ (j:ℝ)-i := sub_nonneg.mpr (by exact_mod_cast hi')
  have hg := countFactor_pos q
  have hw := hn hz hs hu hp hq hl (by positivity : 0 ≤ (j:ℝ)-i+2)
    (hr.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg (Real.log z)))
      (by positivity : 0 ≤ countFactor q*2)))
  refine (measureReal_mono ?_).trans (hb hz hu hp hl H)
  intro ω hω
  change z/16*fraction j i < |X ω| at hω
  refine lt_of_le_of_lt ?_ hω
  rw [fraction_eq hi',← mul_div_assoc, mul_one]
  have hz' := (threshold hf hN).trans_le hz
  have hc' : (j:ℝ)-i+1 ≤ (j:ℝ)-i+2 := by linarith
  refine le_trans ((le_div_iff₀ (by positivity)).mpr hw) ?_
  rw [sq]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_right hc' (by positivity))

structure CellInputs {j : ℕ} {x : ℝ} (s : PointCut a j x)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (u v : UnitTorus) (z d C : ℝ) (k r : ℕ) : Prop where
  start : (supply P).real {ω | z/8 < |s.initialDiff u v W φ ω|} ≤
    4*Real.exp (-(2*d*a.i.length*z^2))
  arc : ∀ i ∈ Finset.Ico s.first (j+1),
    Nonempty (CellsAt (supply P) a.i.length (ratioAt a j x i) z C k r (s.flow P u v i))
  insert : ∀ i ∈ Finset.Ico s.first j,
    Nonempty (CellsAt (supply P) a.i.length (ratioAt a j x i) z C k r (jump P u v a x i))

def LocalStep (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ)
    (rates : Contact.Rates) (e : TailRange) (d : ℝ) : Prop :=
  ∀ K > 0, ∃ C > 0, ∃ k r : ℕ, ∀ᶠ N in atTop, ∀ (a : Course (Space Ω) m), a.i.length = N →
    AdmissibleRecord W φ q m L B J a →
    let g := coupling a.i.strength a.i.ε
    let A := rates.height φ β J * g^2
    ∀ j ≤ a.r.k, ∀ x ∈ a.r.arc j, nearCap a P A g j x → priorSafe a P j →
      Past a P j rates e K → FirstAt a P j x →
      ∀ s : PointCut a j x, ∀ {z}, roughThreshold e.f N 4 ≤ z → z ≤ e.z →
      ∀ u v : UnitTorus, dist u v / Real.exp x ≤ K*(1+|Real.log z|) →
        CellInputs s W φ u v z d C k r

theorem LocalStep.small {d : ℝ} (h : LocalStep W φ m L B J rates e d)
    (hd : 0 < d) (he : e.z ≤ 1) : Small W φ m L B J rates e d := by
  intro K hK
  obtain ⟨C,hC,k,r,ht⟩ := h K hK
  obtain ⟨η,hη,hh⟩ := charge_cell P m hC e.strength hd k r
  refine ⟨η,hη,?_⟩
  filter_upwards [hh,ht] with N hn hs
  intro a ha ho g A j hj x hx hcap hsafe past first s z hz hz' u v hsep
  subst N
  obtain ⟨hu₁,hu₂⟩ := le_min_iff.mp hz'
  have hc := hs a rfl ho j hj x hx hcap hsafe past first s hz hu₂ u v hsep
  refine ⟨hc.start,?_,?_⟩
  · intro i hi
    obtain ⟨t⟩ := hc.arc i hi
    exact hn rfl hj hx s hz hu₁ (hu₂.trans he) hi t
  · intro i hi
    obtain ⟨t⟩ := hc.insert i hi
    exact hn rfl hj hx s hz hu₁ (hu₂.trans he)
      (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hi).1,
        (Finset.mem_Ico.mp hi).2.trans (Nat.lt_succ_self j)⟩) t

end PointCut
end Critical.Shield.Method

