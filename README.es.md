# Mina π-onera

[English](README.md) · **Español**  
**Pascual · Mina π-onera**  /  Investigación matemática asistida por IA

¿Cuántas aristas habría que eliminar para reparar un grafo después de quitar un vértice? Para el caso de 81 vértices que estudiamos, demostramos que hacen falta **al menos cinco eliminaciones adicionales**, si existen tanto el grafo inicial como la reparación.

[Leer la demostración](discoveries/erdos-85/005/paper.es.md) · [Lean](discoveries/erdos-85/005/lean/BridgeEightZ.lean) · [Registro de verificación](discoveries/erdos-85/005/verification.json)

## Resultados publicados

<!-- stats -->
1 problema · 5 notas parciales · 6 teoremas principales comprobados · 0 soluciones completas
<!-- /stats -->

| Fecha | Problema | Nota | Alcance |
|---|---|---|---|
| 2026-12-30 | [Erdős 85](https://www.erdosproblems.com/85) | [005 · Al menos cinco eliminaciones adicionales para reparar un grafo de 81 vértices](discoveries/erdos-85/005/paper.es.md) | Parcial |
| 2026-12-29 | [Erdős 85](https://www.erdosproblems.com/85) | [004 · Al menos cuatro eliminaciones adicionales para reparar un grafo de 81 vértices](discoveries/erdos-85/004/paper.es.md) | Parcial |
| 2026-12-27 | [Erdős 85](https://www.erdosproblems.com/85) | [003 · Una distribución imposible tras eliminar un vértice de un grafo de 81 vértices](discoveries/erdos-85/003/paper.es.md) | Parcial |
| 2026-12-25 | [Erdős 85](https://www.erdosproblems.com/85) | [002 · Al menos tres eliminaciones adicionales en el caso de 81 vértices](discoveries/erdos-85/002/paper.es.md) | Parcial |
| 2026-12-25 | [Erdős 85](https://www.erdosproblems.com/85) | [001 · Cota de eliminación de aristas](discoveries/erdos-85/001/paper.es.md) | Condicional · problema abierto |


## Cómo interpretar los resultados

Cada nota distingue las hipótesis, el enunciado comprobado, los antecedentes y lo que queda abierto. Ambas versiones usan las mismas fuentes Lean. Las dos comprobaciones del certificado comparten el núcleo de Lean. La verificación formal por sí sola no establece originalidad, prioridad ni revisión humana por pares.

Para reproducir la nota 001, instala Lean 4.35.0 y Python 3. Desde la raíz ejecuta

```sh
python lean/verificar.py /path/to/lean-4.35.0/bin
```

[Evidencias de la nota 001](discoveries/erdos-85/001/verification.json) · [Cómo citar](CITATION.cff)

Para comunicar errores o aportar referencias, abre una incidencia e indica la nota, la versión y el paso concreto.
