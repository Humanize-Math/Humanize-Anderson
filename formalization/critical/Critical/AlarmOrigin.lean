import Critical.AlarmReal
import Critical.AlarmAmplitude
import Critical.AlarmIndependent
import Critical.AlarmSparse
import Critical.AlarmInvariant

/-! A physical prefix at a fixed matrix and mass. All deterministic
bounds and the full-radius independent earlier windows follow from
the painted construction on the actual noise. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Modes Seed Filter
open scoped FixedMass Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) {q : Seed.Plan β} {m : Method q.setup} (L B : ℝ)

def Course.Origin (p : Course (Space Ω) m) : Prop :=
  ∃ (N : ℝ) (i : Cutoff) (c x : ℝ) (G : KineticMatrix)
    (hG : matrixCube G (1/8)) (hn : 0 < (⌊i.length⌋₊:ℝ))
    (r : Mesh q.setup N (micro L B i)),
    Fits q.setup N ⌊i.length⌋₊ m.width.B ∧ Start φ (Seed.copy W 0) q.setup L B N i ∧
      Seed.Principal (matrixKinetic G hG) ∧ |c-1| ≤ L/i.ε^2 ∧ |x| ≤ 2*β/1000 ∧
      p = physical W φ m L B N i c x hG hn r

variable {W φ L B} {p : Course (Space Ω) m} {valid : Course (Space Ω) m → Prop}

namespace Course.Origin
variable (h : p.Origin W φ L B)

include h

theorem regular : Regular p := by
  obtain ⟨_,_,_,_,_,hG,hn,r,fit,start,hp,hm,hx,rfl⟩ := h
  exact physical_regular W φ m hG hn r fit start hp hm hx

theorem start : Start φ (Seed.copy W 0) q.setup L B p.N p.i := by
  obtain ⟨_,_,_,_,_,_,_,_,_,start,_,_,_,rfl⟩ := h
  exact start

theorem high : p.i.length ≤ 2*p.N := h.start.high

theorem bounded (k : ℕ) (hk : k ≤ p.r.k) (z : Space Ω) :
    ‖(p.pre k).V z‖ ≤ q.setup.potential/micro L B p.i := by
  obtain ⟨_,_,_,_,_,hG,hn,r,fit,start,hp,hm,_,rfl⟩ := h
  exact physical_bound W φ m hG hn r fit start hp hm _ z k hk

theorem real (k : ℕ) (z : Space Ω) : PreservesReal ((p.pre k).V z) := by
  obtain ⟨_,i,c,_,G,hG,hn,r,_,_,_,_,_,rfl⟩ := h
  exact m.prior_real i r B c (matrixKinetic G hG) (matrixHeat G hG) hn k W φ z

theorem reference (k : ℕ) :
    ∃ (G : KineticMatrix) (hG : matrixCube G (1/8)),
      (p.pre k).ref.D = (matrixKinetic G hG).D ∧ p.a = matrixHeat G hG := by
  obtain ⟨_,i,c,_,G,hG,hn,r,_,_,_,_,_,rfl⟩ := h
  let d := sample φ (Seed.copy W 0) B i c (matrixKinetic G hG)
  let a := matrixHeat G hG
  exact ⟨G,hG,congrArg Kinetic.D ((m.rule W r a ⌊i.length⌋₊).principal r hn d k),rfl⟩

end Course.Origin

theorem Visit.Retained.from_origin {v : Visit (law P : Measure (Space Ω)) valid}
    (b : v.Retained) (h : v.p.Origin W φ L B)
    (hc : Stay.Covariant (law P) (v.p.pre b.k)) {t : ℝ} (ht : 0 < t) :
    Nonempty (Kernel (law P : Measure (Space Ω)) b.effective ht) := by
  obtain ⟨G,hG,hd,ha⟩ := h.reference b.k
  have hb := h.bounded b.k (b.prior.trans v.inside.le)
  obtain ⟨z⟩ : Nonempty (Space Ω) := (Filter.Eventually.exists
    (Filter.Eventually.of_forall (f := ae (law P : Measure (Space Ω))) (fun _ => trivial))).elim
      (fun z _ => ⟨z⟩)
  exact b.kernel hG hd ha (.of_forall (h.real _)) hc
    ((norm_nonneg _).trans (hb z)) (.of_forall hb) ht

end Critical.Shield.Alarm

