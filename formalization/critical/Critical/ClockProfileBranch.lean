import Critical.ClockProfileTrace
import Critical.ClockProfileExtend

/-! The measured scalar and kinetic equations on a subinterval of an actual
physical arc imply a two-loop branch whenever the four contraction estimates hold. -/
noncomputable section
namespace Critical.TwoLoop.Physical
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 550000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {β : ℝ} {s : Setup β} {m : Method s} {valid : Course Z m → Prop}
    {v : Visit μ valid} (r : v.Retained) (j : ℕ)



def T (G : KineticMatrix) (t : ℝ) :=
  trace G (fun k => M r j k t)

def U (G : KineticMatrix) (t : ℝ) :=
  trace G (fun k => connectedEnergy r j k t) / B r j G t

def P (G : KineticMatrix) (t : ℝ) :=
  trace G (fun k => meanProduct r j k t) / (B r j G t)^2

variable {r j} {G : KineticMatrix} {t : ℝ}

local notation "I" => Icc (r.logRadius j) (r.logRadius (j+1))
local notation "I'" => Ioo (r.logRadius j) (r.logRadius (j+1))

namespace Valid
variable [IsProbabilityMeasure μ] (h : Valid r j)
include h

theorem kinetic_deriv (ht : t ∈ I') (hb : 0 < B r j G t) :
    HasDerivAt (T r j G) (B r j G t*(U r j G t + B r j G t*P r j G t)) t := by
  have he (k : Grid 4) : L r j k t =
      connectedEnergy r j k t + meanProduct r j k t := by
    rw [h.energy_integral k (Ioo_subset_Icc_self ht),sub_add_cancel]
  have hw := trace_deriv (F := M r j) (D := L r j) G (fun k => h.avg k ht)
  convert hw using 1
  simp only [he]
  rw [trace_add]
  unfold U P
  field_simp
  ring

end Valid

structure Prices (r : v.Retained) (j : ℕ) (G : KineticMatrix) (i C N l u ω a d : ℝ) : Prop where
  valid : Valid r j
  jacobian : 0 < Real.sqrt G.det
  lo : r.logRadius j ≤ a
  hi : d ≤ r.logRadius (j+1)
  order : a ≤ d
  pos : ∀ t ∈ Icc a d, 0 < B r j G t
  bound : ∀ t ∈ Icc a d, B r j G t ≤ C/N
  inv : ∀ t ∈ Icc a d, 1/B r j G t ≤ C*N
  kin : ∀ t ∈ Icc a d, |T r j G t| ≤ C * B r j G t
  contracts : ∀ t ∈ Icc a d,
    Profile.Fits i C (B r j G t) (T r j G t/B r j G t)
      (Profile.price (B r j G t) ω l u t)
      (J r j G t) (α r j G t) (U r j G t) (P r j G t)

namespace Prices
variable {i C N l u ω a d : ℝ} (p : Prices r j G i C N l u ω a d)
include p

theorem branch [IsProbabilityMeasure μ] :
    ∃ b : Profile.Branch i C N l u ω a d, EqOn b.B (B r j G) (Icc a d) ∧
      EqOn b.T (T r j G) (Icc a d) := by
  have h := p.valid
  have he : Icc a d ⊆ I := Icc_subset_Icc p.lo p.hi
  have he' : Ioo a d ⊆ I' := Ioo_subset_Ioo p.lo p.hi
  have hb := (h.scalar_cont G).mono he
  have ht := trace_cont G (F := M r j) (fun k => (h.cont k).1)
  have hc := trace_cont G (F := connectedEnergy r j) (fun k => (h.energy_cont k).1)
  have hm := trace_cont G (F := meanProduct r j) (fun k => (h.energy_cont k).2)
  have hn := fun t ht => (p.pos t ht).ne'
  apply Profile.realize (J := J r j G) (α := α r j G) (U := U r j G) (P := P r j G)
    p.order hb (ht.mono he) _ _ _ _ _ _ p.pos p.bound p.kin p.contracts
  · exact (h.triple_cont.mono he).div (continuousOn_const.mul (hb.pow 2))
      (fun t ht => mul_ne_zero p.jacobian.ne' (pow_ne_zero _ (hn t ht)))
  · exact ((cont_multiplier v.p.a 0).continuousOn.mul ((h.cont 0).1.mono he)).div
      (continuousOn_const.mul hb) (fun t ht => mul_ne_zero two_ne_zero (hn t ht))
  · exact (hc.mono he).div hb hn
  · exact (hm.mono he).div (hb.pow 2) (fun t ht => pow_ne_zero _ (hn t ht))
  · exact fun t ht => h.scalar_deriv (he' ht) p.jacobian (p.pos t (Ioo_subset_Icc_self ht))
  · exact fun t ht => h.kinetic_deriv (he' ht) (p.pos t (Ioo_subset_Icc_self ht))

end Prices
end Critical.TwoLoop.Physical
