import Critical.Resolver
import Critical.ModeComplete

/-! Reconstruction on the original common domain, including multiplicity. -/
noncomputable section
namespace Critical.Modes
open PAM4D FixedMass Readout MeasureTheory Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

namespace Source
variable {T : Operator} (h : Source T) (p : Equiv.Perm ℕ)
include h in
theorem total : (Submodule.span ℂ (Set.range (vector T ∘ p)))ᗮ = ⊥ := by
  rw [p.surjective.range_comp]
  exact Modes.complete h.compact h.injective h.ortho h.eigen (bound T)

def basis : HilbertBasis ℕ ℂ UnitTorusL2 :=
  HilbertBasis.mkOfOrthogonalEqBot (h.ortho.comp p p.injective) (h.total p)

@[simp] theorem basis_apply (j : ℕ) : h.basis p j = vector T (p j) :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ (h.total p)) j
end Source

namespace Resolver
variable {Z : Type*} [MeasurableSpace Z] {A : Z → Hamiltonian} (d : Resolver A)

def energyAt (z : Z) (j : ℕ) := (value (d.R z) j)⁻¹ - d.shift z

theorem mt (j : ℕ) : Measurable (fun z => d.energyAt z j) :=
  (measurable_value d.mr d.source j).inv.sub d.ms

theorem mono (z : Z) : Monotone (d.energyAt z) := by
  intro i j hij
  exact sub_le_sub ((inv_le_inv₀ ((d.source z).pos i)
    ((d.source z).pos j)).mpr ((d.source z).decreasing hij)) le_rfl

theorem diverges (z : Z) : Tendsto (d.energyAt z) atTop atTop := by
  have h := d.source z
  have hv : Tendsto (value (d.R z)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨eigen_zero h.compact h.ortho h.eigen,
      Eventually.of_forall h.pos⟩
  apply tendsto_atTop.2
  intro b
  filter_upwards [(tendsto_inv_nhdsGT_zero.comp hv).eventually
    (eventually_ge_atTop (b + d.shift z))] with j hj
  exact le_sub_iff_add_le.mpr hj

theorem mem (z : Z) (j : ℕ) : vector (d.R z) j ∈ UnitTorusDomain := by
  have h := d.source z
  have hn := Complex.ofReal_ne_zero.mpr (h.pos j).ne'
  have hm := UnitTorusDomain.smul_mem (value (d.R z) j:ℂ)⁻¹
    ((d.eqn z).inDomain (vector (d.R z) j))
  rwa [h.eigen j,inv_smul_smul₀ hn] at hm

theorem eig (z : Z) (j : ℕ) :
    A z ⟨vector (d.R z) j,d.mem z j⟩ = (d.energyAt z j:ℂ) • vector (d.R z) j := by
  have h := d.source z
  have hn := Complex.ofReal_ne_zero.mpr (h.pos j).ne'
  let u : UnitTorusDomain := ⟨vector (d.R z) j,d.mem z j⟩
  have hg : (A z + ((d.shift z:ℂ) • (1:Operator)).toLinearMap.comp
      UnitTorusDomain.subtype) u = (value (d.R z) j:ℂ)⁻¹ • vector (d.R z) j := by
    apply h.injective
    rw [(d.eqn z).inverse_apply,map_smul,h.eigen j,inv_smul_smul₀ hn]
  rw [energyAt,Complex.ofReal_sub,Complex.ofReal_inv,sub_smul,eq_sub_iff_add_eq]
  exact hg

theorem basis_mem (z : Z) (p : Equiv.Perm ℕ) (j : ℕ) :
    (d.source z).basis p j ∈ UnitTorusDomain := by
  rw [Source.basis_apply]
  exact d.mem _ _

theorem basis_eig (z : Z) (p : Equiv.Perm ℕ) (j : ℕ) :
    A z ⟨(d.source z).basis p j,d.basis_mem z p j⟩ =
      (d.energyAt z (p j):ℂ) • (d.source z).basis p j := by
  exact (congrArg (A z) (Subtype.ext (Source.basis_apply (d.source z) p j))).trans
    ((d.eig z (p j)).trans (congrArg ((d.energyAt z (p j):ℂ) • ·)
      (Source.basis_apply (d.source z) p j).symm))

end Resolver
end Critical.Modes
