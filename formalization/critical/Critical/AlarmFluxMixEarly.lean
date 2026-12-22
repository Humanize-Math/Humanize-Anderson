import Critical.AlarmFluxMixCharge
import Critical.AlarmFluxMeanStart

/-! Initial and insertion costs for the marked column, uniformly
over all later heat times. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance AlarmFluxMixEarlyInstFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) {q : Seed.Plan β} (m : Method q.setup) {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}


theorem charged_jump (h : m.Profiles) (hmv : MovingProbes m) :
    ∃ C A d N : ℝ, 0 ≤ C ∧ 0 ≤ A ∧ 0 < d ∧ ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s} (r : Scan.Track v),
      v.p.Origin W φ L B → N ≤ v.p.i.length → ∀ {j}, j < r.k →
      let x := r.logRadius (j+1)
      Charge (supply P) (fun z => J r (j+1) x z - J r j x z) x
        (toll C (A*Real.exp (-(d*v.p.i.length)))) := by
  obtain ⟨A,d,hA,hd,hM⟩ := Mark.jump_first q
  obtain ⟨H,b,N₁,hH,hb,hT⟩ := Mark.tape_changes (L := L) (B := B) W φ m h
  obtain ⟨D,hD,hh⟩ := heat_charge hb hH
  obtain ⟨N₂,hm⟩ := eventually_atTop.1 hM
  obtain ⟨N₃,hfit⟩ := eventually_atTop.1 (fits q.setup (2*Real.pi))
  refine ⟨D,A,d,max N₁ (max N₂ (2*N₃)),hD,hA,hd,?_⟩
  intro s v r ho hlen j hj x
  obtain ⟨hn₁,hn⟩ := max_le_iff.mp hlen
  obtain ⟨hn₂,hn₃⟩ := max_le_iff.mp hn
  have hj' := (hj.trans_le r.prior).trans v.inside
  have hπ := (hfit v.p.N (by linarith only [hn₃,ho.high]) v.p.i ho.start.low).patch v.p.r _ hj'
  let V := fun z => J r (j+1) x z - J r j x z
  have he : changeAt r j =
      fun z => (radiusTime x)⁻¹ • raw (Force.eighth x) (V z) := by
    funext z
    unfold V
    rw [raw_sub,smul_sub]
    rfl
  have hvar := hm _ hn₂ r ho rfl hj hπ
  have hcell := hT ho hn₁ r j hj
  rw [← Scan.jump_radius r hj,he] at hvar hcell
  refine hh (by positivity) (jump_control r ho hmv hj) ?_ hvar
  obtain ⟨F,_,hF,eq⟩ := hcell
  change ∀ z p l, |((radiusTime x)⁻¹ • raw (Force.eighth x) (V z)) (p,l)| ≤ _
  intro z p l
  have hz : (radiusTime x)⁻¹ • raw (Force.eighth x) (V z) =
    F (m.data W φ v.p.i v.p.r (j+1) z) := congrFun eq z
  rw [hz]
  exact hF.edges _ p l

theorem charged_start (h : m.Profiles) (hmv : MovingProbes m)
    {A : ℝ} (hA : 0 ≤ A) (hb : 0 < B) :
    ∃ C D N : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s} {c : ℝ}, v.p.Born W φ L B c →
      N ≤ v.p.i.length → v.p.i.strength ≤ 2*Real.pi →
      |c-1| * v.p.i.ε^2 * Real.sqrt v.p.i.length ≤ A →
      let x := Boot.start v
      Charge (supply P) (fun z => J (full v) 0 x z - 1) x (toll C (D*billJ v.p.i.length)) := by
  obtain ⟨H,b,N₁,hH,hb',htape⟩ := Mark.defect_tape (L := L) (B := B) W φ m h
  obtain ⟨D,N₂,hD,hM⟩ := Mark.defect_moments (L := L) W φ m hA hb
  obtain ⟨C,hC,hc⟩ := heat_charge hb' hH
  refine ⟨C,D,max (max N₁ N₂) 1,hC,hD,?_⟩
  intro s v c ho hn hs hm x
  obtain ⟨hn₁,hn₂⟩ := max_le_iff.mp (le_of_max_le_left hn)
  obtain ⟨F,hF,hl,he⟩ := htape ho.origin hn₁
  have hvar := hM ho hn₂ hs hm F hF he
  let V := fun z => J (full v) 0 x z - 1
  have he' : (fun z => ((Real.exp x)^2)⁻¹ • raw (Force.eighth x) (V z)) =
      F ∘ m.data W φ v.p.i v.p.r 0 := he
  have hh : Moments (supply P) id (fun z => (radiusTime x)⁻¹ • raw (Force.eighth x) (V z))
      (Real.exp x) v.p.i.length D (1/Real.sqrt v.p.i.length) := by
    change Moments _ _ (fun z => ((Real.exp x)^2)⁻¹ • raw (Force.eighth x) (V z)) _ _ _ _
    rw [he']
    exact hvar
  refine hc (mul_nonneg hD (billJ_nonneg (le_of_max_le_right hn)))
    (subtract_one (controlJ _ ho.origin hmv (Nat.zero_le _) (Boot.start_region v)).1) ?_ ?_
  · intro z p l
    have hz : (radiusTime x)⁻¹ • raw (Force.eighth x) (V z) =
      F (m.data W φ v.p.i v.p.r 0 z) := congrFun he' z
    change |((radiusTime x)⁻¹ • raw (Force.eighth x) (V z)) (p,l)| ≤ _
    rw [hz]
    exact hl.edges _ p l
  intro p l
  have ht := (hh p l 1 Nat.one_pos).2
  simp only [pow_one] at ht
  exact ht

end Critical.Shield.Alarm.OffBall.Source.Mark

