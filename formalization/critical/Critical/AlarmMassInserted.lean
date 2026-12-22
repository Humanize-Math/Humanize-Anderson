import Critical.AlarmMassJumps
import Critical.AlarmFaults

/-! Identification of the insertion measurement at an actual
first-exit visit. The probability used for each cell is supplied by
the induction strictly before that visit. -/
noncomputable section
namespace Critical.Shield.Alarm
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {κ c H J : ℝ} {p : Course (Space Ω) m} {j : ℕ}

namespace Mass
variable {a : RealAxis.HeatSymbol} {d : Kinetic} {s δ : ℝ} {e f g k : Medium a d s δ}

theorem state_congr (he : e.U = f.U) (u : UnitTorusL2) : e.state u = f.state u := by
  have hh : e.step.R = f.step.R := by
    have hi := e.step.eqn
    have hi' {V W : UnitTorusOperator} (h : V = W) (R : UnitTorusOperator)
        (hh : IsDomainInverse (Local.op a (d.D + V.toLinearMap.comp UnitTorusDomain.subtype) s) R) :
        IsDomainInverse (Local.op a (d.D + W.toLinearMap.comp UnitTorusDomain.subtype) s) R :=
      h ▸ hh
    exact (hi' he _ hi).unique f.step.eqn
  rw [Medium.state,Medium.state,hh,he]

theorem face_congr {w : ℝ} {e f g k : Medium a d (w^2) δ} (he : e.U = f.U) (hg : g.U = k.U) : face e g = face f k := by
  rw [face,face,he,hg,state_congr he,state_congr hg]

end Mass

def Course.Inserted (p : Course (Space Ω) m) (j : ℕ) (T : Space Ω → ℝ) : Prop :=
  ∀ z, ∃ e f : Medium p.a (p.pre 0).ref ((crossRadius p.r j)^2) (10*q.setup.δ),
    e.U = (p.pre (j+1)).V z ∧ f.U = (p.pre j).V z ∧ T z = face e f

theorem Visit.Retained.cross_form (r : v.Retained) (h : v.p.Origin W φ L B)
    (hj : j < r.k) : v.p.Inserted j (r.inserted h hj) := by
  intro z
  have hh : ∃ e f : Medium v.p.a (v.p.pre 0).ref
      ((Real.exp (r.logRadius (j+1)))^2) (10*q.setup.δ),
      e.U = (v.p.pre (j+1)).V z ∧ f.U = (v.p.pre j).V z ∧ r.inserted h hj z = face e f := by
    let e := r.medium h hj (r.outgoing hj) z
    let f := r.medium h hj.le (r.incoming hj) z
    have he : e.U = (v.p.pre (j+1)).V z := (r.medium_eq h hj (r.outgoing hj) z).1
    have hf : f.U = (v.p.pre j).V z := (r.medium_eq h hj.le (r.incoming hj) z).1
    refine ⟨e,f,he,hf,?_⟩
    rw [face,he,hf]
    rfl
  have hw : Real.exp (r.logRadius (j+1)) = crossRadius v.p.r j := by
    rw [Visit.Retained.logRadius,if_pos (show j+1 ≤ r.k from hj),
      Real.exp_log (Real.sqrt_pos.mpr (v.p.r.pos _))]
  rw [hw] at hh
  exact hh

theorem Course.Born.insertion (h : p.Born W φ L B c) (hk : Slope (10*q.setup.δ) κ)
    (hj : j+1 < p.r.k) (hπ : 2*Real.pi*crossRadius p.r j ≤ 1)
    (hH : 8*m.separation φ L B*⌊p.i.length⌋₊ ≤ H)
    (hJ : 0 ≤ J) (ha : ∀ l, (supply P).real (p.site j l).event ≤ J)
    {T : Space Ω → ℝ} (hT : p.Inserted j T) :
    ∃ c₀ : ℝ, (∫ z, (T z-c₀)^2 ∂(supply P)) ≤ jumpFee q.setup κ p.τ H J := by
  obtain ⟨N,i,x,G,hG,hn,r,fit,start,hp,hm,_,rfl⟩ := h
  let d := matrixKinetic G hG
  let a := matrixHeat G hG
  let y := original W φ i B c d
  let u := m.data W φ i r j
  have hn' : 1 ≤ (⌊i.length⌋₊:ℝ) := by
    have hi : (0:ℕ) < ⌊i.length⌋₊ := by exact_mod_cast hn
    exact_mod_cast (show (1:ℕ) ≤ ⌊i.length⌋₊ from hi)
  obtain ⟨b⟩ := crossing i m r B c hn j hG fit start.good hp
    (base_clipped i B c d j start.hl start.hb hm) hj hk hπ
  have hj' : j < r.k := (Nat.lt_succ_self _).trans hj
  obtain ⟨h₁,h₂,h₃⟩ := jump_geometry (m := m) (r := r) φ start.hl start.hb hn' hj' hH
  have ht (z) : T z = b.observed W φ z := by
    obtain ⟨e,f,he,hf,hz⟩ := hT z
    have h₀ : (b.pre (u z)).U =
        (m.prior W r a hn y j).V z := by
      rw [b.before]
      unfold u
      suffices hh : ∀ l ≤ j, (m.startAt i r B c d a hn j l).V (m.data W φ i r j z) =
          (m.prior W r a hn y l).V z from hh j le_rfl
      rintro (_|l) hl
      · rfl
      · exact m.same_potential W φ i r B c d a hn j z l (Nat.le_of_succ_le hl)
          (fun _ => true)
    have h₄ : (b.post (u z)).U =
        (m.prior W r a hn y (j+1)).V z := by
      rw [b.after]
      exact m.same_potential W φ i r B c d a hn j z j le_rfl (fun _ => true)
    exact hz.trans (face_congr (he.trans h₄.symm) (hf.trans h₀.symm))
  simp_rw [ht]
  exact b.observed_cost W φ hn' h₁ h₂ h₃ hJ (fun k =>
    (measureReal_mono (m.alarms W r a hn y j k)).trans (ha k))

theorem Visit.Retained.jump_charge (r : v.Retained) (h : v.p.Origin W φ L B)
    (hk : Slope (10*q.setup.δ) κ) (hj : j < r.k) (hπ : 2*Real.pi*crossRadius v.p.r j ≤ 1)
    (hH : 8*m.separation φ L B*⌊v.p.i.length⌋₊ ≤ H) :
    ∃ c₀ : ℝ, (∫ z, (r.inserted h hj z-c₀)^2 ∂(supply P)) ≤
      jumpFee q.setup κ v.p.τ H (Real.exp (-(β/2)*v.p.i.length)) := by
  obtain ⟨_,hb⟩ := h.born
  have hj' : j < v.j := hj.trans_le r.prior
  refine hb.insertion hk (lt_of_le_of_lt hj' v.inside) hπ hH (Real.exp_pos _).le ?_
    (r.cross_form h hj)
  intro k
  exact (ENNReal.toReal_mono (ENNReal.ofReal_ne_top) (v.prior_cost h.regular j hj' k)).trans_eq
    (ENNReal.toReal_ofReal (Real.exp_pos _).le)

end Critical.Shield.Alarm
