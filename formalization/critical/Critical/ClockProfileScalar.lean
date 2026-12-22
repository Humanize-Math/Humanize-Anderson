import Critical.ClockProfileModes

/-! The exact scalar variance equation with the anisotropic Jacobian and
the zero-mode factor of the massive heat kernel. -/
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


def B (G : KineticMatrix) (t : ℝ) := r.profile j t / Real.sqrt G.det

def α (G : KineticMatrix) (t : ℝ) :=
  Mass.factor v.p.a t * M r j 0 t / (2*B r j G t)

def J (G : KineticMatrix) (t : ℝ) :=
  2*triple μ (r.field j t) v.p.a t / (Real.sqrt G.det*(B r j G t)^2)

variable {r j} {G : KineticMatrix} {t : ℝ}

local notation "I" => Icc (r.logRadius j) (r.logRadius (j+1))
local notation "I'" => Ioo (r.logRadius j) (r.logRadius (j+1))

theorem cont_multiplier (a : RealAxis.HeatSymbol) (k : Grid 4) :
    Continuous (fun t => multiplier a t k) := by
  unfold multiplier radiusTime freeHeatSymbol
  fun_prop

namespace Valid
variable [IsProbabilityMeasure μ] (h : Valid r j)
include h

theorem scalar_cont (G : KineticMatrix) : ContinuousOn (B r j G) I := by
  obtain ⟨⟨x⟩,_⟩ := h.moments 0
  exact x.variance_cont.div_const _

theorem price_eq (ht : t ∈ I) :
    Moment.drift μ (r.X j t) (r.Y j t) =
      2*triple μ (r.field j t) v.p.a t +
        4*Mass.factor v.p.a t*M r j 0 t*r.profile j t := by
  obtain ⟨⟨x⟩,⟨y⟩⟩ := h.moments 0
  rw [triple_eq _ _ _ _ (h.symm t ht)]
  exact x.split y ht (Mass.factor v.p.a t)

theorem triple_cont :
    ContinuousOn (fun t => 2*triple μ (r.field j t) v.p.a t) I := by
  obtain ⟨⟨x⟩,⟨y⟩⟩ := h.moments 0
  have hc : ContinuousOn (fun t => 4*Mass.factor v.p.a t*M r j 0 t*r.profile j t) I :=
    ((continuousOn_const.mul (cont_multiplier v.p.a 0).continuousOn).mul
      (h.cont 0).1).mul x.variance_cont
  have hd : ContinuousOn (fun t => Moment.drift μ (r.X j t) (r.Y j t)) I := x.drift_cont y
  refine (hd.sub hc).congr ?_
  intro t ht
  simp only [Pi.sub_apply,h.price_eq ht,add_sub_cancel_right]

theorem scalar_deriv (ht : t ∈ I')
    (hg : 0 < Real.sqrt G.det) (hb : 0 < B r j G t) :
    HasDerivAt (B r j G) ((B r j G t)^2*(J r j G t+8*α r j G t)) t := by
  obtain ⟨⟨x⟩,⟨y⟩⟩ := h.moments 0
  have he : HasDerivAt (r.profile j) (Moment.drift μ (r.X j t) (r.Y j t)) t :=
    x.variance_deriv y (fun _ hs z => h.deriv 0 hs z) ht
  rw [h.price_eq (Ioo_subset_Icc_self ht)] at he
  convert he.div_const (Real.sqrt G.det) using 1
  unfold J α
  have hv : r.profile j t = B r j G t * Real.sqrt G.det :=
    (div_mul_cancel₀ _ hg.ne').symm
  rw [hv]
  field_simp
  ring

end Valid
end Critical.TwoLoop.Physical
