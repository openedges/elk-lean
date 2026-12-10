/*******************************************************************************
 * Copyright (c) 2026 elk-lean contributors.
 *
 * This program and the accompanying materials are made available under the
 * terms of the Eclipse Public License 2.0 which is available at
 * http://www.eclipse.org/legal/epl-2.0.
 *
 * SPDX-License-Identifier: EPL-2.0 OR GPL-3.0-or-later
 *******************************************************************************/
package org.eclipse.elk.lean.baseline;

import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.Paths;
import java.util.Collection;

import org.eclipse.elk.core.data.ILayoutMetaData;
import org.eclipse.elk.core.data.LayoutMetaDataService;
import org.eclipse.elk.graph.json.JsonMetaDataConverter;

import com.google.gson.JsonArray;

/**
 * Dumps the layout metadata of ELK Java exactly as {@code elkjs}' {@code knownLayoutOptions()},
 * {@code knownLayoutAlgorithms()} and {@code knownLayoutCategories()} report it:
 * {@link JsonMetaDataConverter#toJson} over {@code LayoutMetaDataService.getInstance()}'s
 * {@code getOptionData()}, {@code getAlgorithmData()} and {@code getCategoryData()}, as the Gson
 * {@code JsonArray.toString()}. The service is used as ELK registers itself (the core options, then the
 * {@code ServiceLoader} providers in class path order); no provider is registered by hand.
 *
 * <pre>
 *   sh scripts/run_java_baseline.sh --metadata &lt;out_dir&gt;
 * </pre>
 *
 * writes {@code options.json}, {@code algorithms.json} and {@code categories.json} (one line each).
 */
public final class ElkMetaDump {

    private ElkMetaDump() {
    }

    private static String dump(final Collection<? extends ILayoutMetaData> data) {
        final JsonArray array = new JsonArray();
        for (final ILayoutMetaData d : data) {
            array.add(JsonMetaDataConverter.toJson(d));
        }
        return array.toString() + "\n";
    }

    public static void main(final String[] args) throws IOException {
        if (args.length != 1) {
            System.err.println("usage: ElkMetaDump <out_dir>");
            System.exit(2);
        }
        final Path out = Paths.get(args[0]).toAbsolutePath().normalize();
        Files.createDirectories(out);
        final LayoutMetaDataService service = LayoutMetaDataService.getInstance();
        Files.write(out.resolve("options.json"),
                dump(service.getOptionData()).getBytes(StandardCharsets.UTF_8));
        Files.write(out.resolve("algorithms.json"),
                dump(service.getAlgorithmData()).getBytes(StandardCharsets.UTF_8));
        Files.write(out.resolve("categories.json"),
                dump(service.getCategoryData()).getBytes(StandardCharsets.UTF_8));
    }
}
